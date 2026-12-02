"""Emit a Lean signed-dominance certificate for a verified case-35 frontier."""
from collections import Counter, defaultdict
import argparse
import gzip
import json
import re
from pathlib import Path

from order3_case35_masked_certificate_cover import minimum_cover
from order3_case35_grouped_prefix_frontier import frontier, verify
from order3_case35_h19_zero_twelve_certificates import BASE, POS

ROOT = Path(__file__).resolve().parent
CASES = {
    148: ('16-36', 'PlaneCase35Sixteen36MaskedSeparator',
          '407d4c4b9366bf4ba4ca56cd30adea2e49a2a58029b271eb293ebb516b21e0ca'),
    147: ('16-36', 'PlaneCase35Sixteen36CircuitCover',
          '080a45e4c6a22e4a66f44f1b6f0d26d8bc85be5441dc311f1913fcfb3c5a81f7'),
    140: ('15-36', 'PlaneCase35Fifteen36MaskedContext',
          '1722407ecc2bff26437534aedc2a6f14a9f128a03a24a175ec5c077a017c13f9'),
    139: ('15-36', 'PlaneCase35Fifteen36CircuitContext',
          'df3410a816d59a151932f341e4248f72211fc9f56940005120c30d129105bedc'),
    136: ('14-43', 'PlaneCase35Fourteen43MaskedWitnesses',
          '444dc5206535c4ab98a77d8d5095243d1bbfbde7709fcd036b1ebfb6322c177a'),
    134: ('14-42', 'PlaneCase35Fourteen42MaskedWitnesses',
          '81391152a1465b6e3b8c57ad18ec7a15627ff25236ede20217e3b3481eecaf4b'),
    126: ('11-43', 'PlaneCase35Eleven43SignedWitnesses',
          '116279d37d1e008fd80ae55b27a9ba78e57b76659de15788d4e62af7aea5f3ab'),
    127: ('13-36', 'PlaneCase35Thirteen36SignedCover',
          '410c52d6e3cf3ecf8cb7cee505fecbfb069fb9ae6d27f28ac6d0baa5b1f84ed3'),
    128: ('13-42', 'PlaneCase35Thirteen42UniformReads',
          '30c6e2f84c95b34c43e22423fc3749a670cbf7d02e0ddbc7bea943962187ae80'),
}


def supplies(donor, target, guard):
    return any((x & target & POS) == (target & POS)
               and ((x & target) >> 52) == (x >> 52) for x in (donor, donor & guard))


def numeral(value):
    # A truth column has ten base-2^52 limbs, one per block of 52 rows.
    digits = []
    while value:
        digits.append(value & POS)
        value >>= 52
    return 'pack [' + ', '.join(map(str, reversed(digits))) + ']'


def replay_source(source, products, ranks, uniform=False):
    """Decode the serialized Lean numerals and audit coverage one bit at a time."""
    section = source.split('private def blocks', 1)[1].split(':=', 1)[1]
    section = section.split('private def dom', 1)[0]

    def unpack(match):
        limbs = [int(x) for x in match[1].split(', ')] if match[1] else []
        if any(n < 0 or n >= 2**52 for n in limbs):
            raise ValueError('invalid 52-bit limb')
        return str(sum(n << (52*i) for i, n in enumerate(reversed(limbs))))

    data = re.sub(r'pack \[([^\]]*)\]', unpack, section).replace('(', '[').replace(')', ']')
    seen = set()
    for a, b, floor, targets in json.loads(data):
        if (a, b, floor) not in ranks or floor < 20:
            raise ValueError('serialized row does not match a verified rank')
        choices = (a, b, a & BASE[32], b & BASE[32])
        def covers(w, target):
            return (all(not (target >> j & 1) or (w >> j & 1) for j in range(52))
                    and all(not (w >> j & 1) or (target >> j & 1) for j in range(52, 520)))

        if not any(covers(w, BASE[3] & BASE[15]) for w in choices):
            raise ValueError('no signed cover for the anchor')
        if uniform:
            if not any(all(covers(w, t) for t in targets) for w in choices):
                raise ValueError('no single read covers every product in the block')
        elif not all(any(covers(w, t) for w in choices) for t in targets):
            raise ValueError('no signed cover for serialized target')
        if seen.intersection(targets) or len(set(targets)) != len(targets):
            raise ValueError('duplicate product')
        seen.update(targets)
    if seen != products:
        raise ValueError('serialized products differ from the inherited frontier')


def uniform_groups(products, records, first, guard, *, verify_private=False):
    """Minimize the number of fixed pool/read choices at the best available floors."""
    def dominates(x, t):
        return (x & t & POS) == (t & POS) and (x >> 52) == ((x & t) >> 52)

    clauses = {t: set() for t in products}
    floors = {t: 0 for t in products}
    for i, (a, b, floor) in enumerate(records):
        reads = (a, a & guard, b, b & guard)
        if not any(dominates(x, first) for x in reads):
            continue
        for j, y in enumerate(reads):
            for t in products:
                if floor >= floors[t] and dominates(y, t):
                    if floor > floors[t]:
                        floors[t] = floor
                        clauses[t].clear()
                    clauses[t].add(4 * i + j)
    selected = set(minimum_cover(map(frozenset, clauses.values())))
    if verify_private:
        # A private product forces its record even when any of its reads may be used.
        private = {}
        for j, target in enumerate(sorted(products)):
            eligible = {wire // 4 for wire in clauses[target]}
            if len(eligible) == 1:
                private.setdefault(next(iter(eligible)), j)
        if len(private) != len(records) or len(selected) != len(private):
            raise ValueError('private products do not certify the reported minimum')
        print('private product positions (sorted frontier, one per record)',
              [private[i] for i in range(len(records))])
    grouped = defaultdict(list)
    for t in sorted(products):
        grouped[min(selected & clauses[t])].append(t)
    print('minimum fixed ledger/read choices', len(selected))
    print('block size / multiplicity', sorted(Counter(map(len, grouped.values())).items()))
    return [(key // 4, targets) for key, targets in sorted(grouped.items())]


def main(checkpoint):
    pair, name, digest = CASES[checkpoint]
    stem = 'case35-h19-' + pair + ('-mask1' if checkpoint in (134, 136, 140, 148) else '-mask0')
    output = ROOT / 'results'
    left, right = frontier(output / f'{stem}-postmask-frontier-{checkpoint-1}.json.gz', digest)
    modes = ['grouped', 'weighted']
    if checkpoint == 128:
        modes.append('target21-seed0')
    records = [verify(json.loads(line)) for mode in modes
               for line in gzip.open(output / f'{stem}-{mode}-{checkpoint}.jsonl.gz')]
    first, guard = BASE[3] & BASE[15], BASE[32]
    def hit(a, b, t):
        return supplies(a, t, guard) or supplies(b, t, guard)

    if checkpoint in (128, 134, 136, 139, 140, 147, 148):
        assignments = uniform_groups(left | right, records, first, guard,
                                     verify_private=checkpoint in (134, 136, 147, 148))
    else:
        groups = defaultdict(list)
        for product in sorted(left | right):
            chosen = max((i for i, (a,b,k) in enumerate(records)
                          if hit(a,b,first) and hit(a,b,product)), key=lambda i: records[i][2])
            groups[chosen].append(product)
        assignments = sorted(groups.items())
    if checkpoint == 147:
        clauses = [frozenset(i for i, (a, b, floor) in enumerate(records)
                             if floor >= 20 and hit(a, b, first) and hit(a, b, product))
                   for product in sorted(left | right)]
        forced = {next(iter(c)) for c in clauses if len(c) == 1}
        if len(forced) != 23 or not all(forced & c for c in clauses):
            raise ValueError('expected the 23 forced records to cover the full frontier')
        print('forced and sufficient records for exclusion', sorted(i+1 for i in forced))
    blocks = []
    hist = Counter()
    for i, products in assignments:
        a,b,k = records[i]
        hist[k] += len(products)
        blocks.append(f'({numeral(a)}, {numeral(b)}, {k}, [' +
                      ',\n    '.join(map(numeral,products))+'])')
    definitions = [
        ('pack','List Nat → Nat','fun ds => ds.foldl (fun n d => n * 4503599627370496 + d) 0'),
        ('guard','Nat',numeral(guard)), ('first','Nat',numeral(first)),
        ('blocks','List (Nat × Nat × Nat × List Nat)','[\n  '+',\n  '.join(blocks)+']'),
        ('dom','Nat → Nat → Bool',
         'fun x y => ((x &&& y &&& 4503599627370495) == (y &&& 4503599627370495)) &&\n'
         '      (((x &&& y) >>> 52) == (x >>> 52))'),
        ('hit','Nat → Nat → Nat → Bool',
         'fun a b p => dom a p || dom (a &&& guard) p || dom b p || dom (b &&& guard) p')]
    prop = """∀ row ∈ blocks, 20 ≤ row.2.2.1 ∧ hit row.1 row.2.1 first = true ∧
      ∀ p ∈ row.2.2.2, hit row.1 row.2.1 p = true"""
    proof = '  decide'
    if checkpoint == 127:
        definitions.append(('choices', 'Nat → Nat → List Nat',
                            'fun a b => [a, a &&& guard, b, b &&& guard]'))
        prop += """
  ∧ ∀ F : Nat → Nat → Prop,
        (∀ x y a b, dom x a = true → dom y b = true → F x y → F a b) →
        (∀ x ∈ choices row.1 row.2.1, ∀ y ∈ choices row.1 row.2.1, F x y) →
        F first p"""
        # The two targets share one certified pool; their mask choices may differ.
        proof = """  have table : ∀ row ∈ blocks, 20 ≤ row.2.2.1 ∧ hit row.1 row.2.1 first = true ∧
      ∀ p ∈ row.2.2.2, hit row.1 row.2.1 p = true := by decide
  have selectWire (a b t : Nat) (h : hit a b t = true) :
      ∃ x ∈ choices a b, dom x t = true := by
    simp only [hit, Bool.or_eq_true] at h
    rcases h with ((h | h) | h) | h
    · exact ⟨a, by simp [choices], h⟩
    · exact ⟨a &&& guard, by simp [choices], h⟩
    · exact ⟨b, by simp [choices], h⟩
    · exact ⟨b &&& guard, by simp [choices], h⟩
  intro row hr
  obtain ⟨cost, anchor, products⟩ := table row hr
  refine ⟨cost, anchor, ?_⟩
  intro p hp
  refine ⟨products p hp, ?_⟩
  intro F transfer allPairs
  obtain ⟨x, hx, dx⟩ := selectWire _ _ _ anchor
  obtain ⟨y, hy, dy⟩ := selectWire _ _ _ (products p hp)
  exact transfer x y first p dx dy (allPairs x hx y hy)"""
    if checkpoint in (128, 134, 136, 139, 140, 147, 148):
        definitions = [item for item in definitions if item[0] != 'hit']
        definitions.append(('choices', 'Nat → Nat → List Nat',
                            'fun a b => [a, a &&& guard, b, b &&& guard]'))
        prop = """∀ row ∈ blocks, 20 ≤ row.2.2.1 ∧
      ∃ x ∈ choices row.1 row.2.1, ∃ y ∈ choices row.1 row.2.1,
        dom x first = true ∧ (∀ p ∈ row.2.2.2, dom y p = true) ∧
        ∀ F : Nat → Nat → Prop,
          (∀ u v a b, dom u a = true → dom v b = true → F u v → F a b) →
          F x y → ∀ p ∈ row.2.2.2, F first p"""
        finite_proof = """  have finiteCover : ∀ row ∈ blocks, 20 ≤ row.2.2.1 ∧
      ∃ x ∈ choices row.1 row.2.1, ∃ y ∈ choices row.1 row.2.1,
        dom x first = true ∧ ∀ p ∈ row.2.2.2, dom y p = true := by decide
"""
        proof = finite_proof + """  intro row hr
  obtain ⟨cost, x, hx, y, hy, anchor, products⟩ := finiteCover row hr
  refine ⟨cost, x, hx, y, hy, anchor, products, ?_⟩
  intro F transfer h p hp
  exact transfer x y first p anchor (products p hp) h"""
    extra_source = ''
    if checkpoint in (134, 136, 139, 140, 147, 148):
        extra_source = """private theorem pointwise (x y i : Nat) (h : dom x y = true) :
    if i < 52 then y.testBit i ≤ x.testBit i else x.testBit i ≤ y.testBit i := by
  simp only [dom, Bool.and_eq_true, beq_iff_eq] at h
  split
  next small =>
    have eq := congrArg (fun z : Nat => z.testBit i) h.1
    change ((x &&& y &&& (2^52-1)).testBit i) = ((y &&& (2^52-1)).testBit i) at eq
    simp only [Nat.testBit_and, Nat.testBit_two_pow_sub_one, decide_eq_true small, Bool.and_true] at eq
    cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all
  next large =>
    have eq := congrArg (fun z : Nat => z.testBit (i-52)) h.2
    have idx : 52 + (i-52) = i := by omega
    simp [Nat.testBit_shiftRight, Nat.testBit_and, idx] at eq
    cases hx : x.testBit i <;> cases hy : y.testBit i <;> simp_all
"""
        prop = """∀ row ∈ blocks, 20 ≤ row.2.2.1 ∧
      ∃ x ∈ choices row.1 row.2.1, ∃ y ∈ choices row.1 row.2.1,
        ∀ p ∈ row.2.2.2, ∀ i : Nat, ∀ f : Bool → Bool → Bool,
          (∀ a b c d, a ≤ c → b ≤ d → f a b ≤ f c d) →
          if i < 52 then f (first.testBit i) (p.testBit i) ≤ f (x.testBit i) (y.testBit i)
          else f (x.testBit i) (y.testBit i) ≤ f (first.testBit i) (p.testBit i)"""
        proof = finite_proof + """  intro row hr
  obtain ⟨cost, x, hx, y, hy, ax, products⟩ := finiteCover row hr
  refine ⟨cost, x, hx, y, hy, ?_⟩
  intro p hp i f mono
  have a := pointwise x first i ax
  have b := pointwise y p i (products p hp)
  by_cases small : i < 52 <;> simp only [small, if_true, if_false] at a b ⊢ <;>
    exact mono _ _ _ _ a b"""
    imports = 'import Init'
    if checkpoint in (139, 140, 147, 148):
        # Inline the previously checked evaluator induction to keep the proof standalone.
        transport = (ROOT.parent/'lean/PEqualNP/Research/PlaneSignedCircuitTransport.lean').read_text()
        imports, helpers = transport.split('namespace PEqualNP.Research\n', 1)
        extra_source += helpers.split('/-- A separator', 1)[0]
    if checkpoint in (139, 140, 147):
        extra_source += """
private theorem contextOrder (pre mid post : List Bool) {a b x y : Bool}
    (ax : a ≤ x) (by' : b ≤ y) :
    List.Forall₂ (· ≤ ·) (pre ++ a :: (mid ++ b :: post))
                          (pre ++ x :: (mid ++ y :: post)) := by
  have same (v : List Bool) : List.Forall₂ (· ≤ ·) v v := by
    induction v with
    | nil => exact .nil
    | cons h t ih => exact .cons (le_refl h) ih
  exact List.rel_append (same pre) (.cons ax (List.rel_append (same mid) (.cons by' (same post))))
"""
        prop = """∀ row ∈ blocks, 20 ≤ row.2.2.1 ∧
      ∃ x ∈ choices row.1 row.2.1, ∃ y ∈ choices row.1 row.2.1,
        ∀ p ∈ row.2.2.2, ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C →
        ∀ (pre mid post : List Bool) (i j : Nat),
          let val := fun (u v : Nat) =>
            (C.wires (pre ++ u.testBit i :: (mid ++ v.testBit i :: post))).getD j false
          if i < 52 then val first p ≤ val x y else val x y ≤ val first p"""
        proof = finite_proof + """  intro row hr
  obtain ⟨cost, x, hx, y, hy, ax, products⟩ := finiteCover row hr
  refine ⟨cost, x, hx, y, hy, ?_⟩
  intro p hp C mono pre mid post i j
  have ok : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
    intro g hg
    simpa using (mono g hg).1
  have a := pointwise x first i ax
  have b := pointwise y p i (products p hp)
  dsimp only
  by_cases small : i < 52 <;> simp only [small, if_true, if_false] at a b ⊢ <;>
    exact readOrder (propagate C.gates ok (contextOrder pre mid post a b)) j"""
    if checkpoint == 148:
        # A port may read the anchor, the product, or a fixed background column.
        # Mapping the same port list also covers duplicated and permuted reads.
        definitions.append(('inputs', 'List (Bool ⊕ Nat) → Nat → Nat → Nat → List Bool',
                            'fun ports a b i => ports.map (Sum.elim (fun which =>\n'
                            '    if which then b.testBit i else a.testBit i) (fun n => n.testBit i))'))
        extra_source += """

private theorem orderPorts (ports : List (Bool ⊕ Nat)) (a b x y i : Nat)
    (ha : a.testBit i ≤ x.testBit i) (hb : b.testBit i ≤ y.testBit i) :
    List.Forall₂ (· ≤ ·) (inputs ports a b i) (inputs ports x y i) := by
  induction ports with
  | nil => exact .nil
  | cons port tail ih =>
    apply List.Forall₂.cons _ ih
    cases port with
    | inl which => cases which <;> first | exact ha | exact hb
    | inr n => exact le_refl _
"""
        prop = """∀ row ∈ blocks, 20 ≤ row.2.2.1 ∧
      ∃ x ∈ choices row.1 row.2.1, ∃ y ∈ choices row.1 row.2.1,
        ∀ p ∈ row.2.2.2, ∀ C : PEqualNP.CircuitLowerBounds.Circuit,
        PEqualNP.MetaComplexity.Monotone2 C → ∀ ports : List (Bool ⊕ Nat),
        (∀ i < 520, C.eval (inputs ports first p i) = decide (i < 52)) →
         ∀ i < 520, C.eval (inputs ports x y i) = decide (i < 52)"""
        proof = finite_proof + """  intro row hr
  obtain ⟨cost, x, hx, y, hy, anchor, products⟩ := finiteCover row hr
  refine ⟨cost, x, hx, y, hy, ?_⟩
  intro p hp C mono ports separates i hi
  have ok : ∀ g ∈ C.gates, g.op = GateOp.and ∨ g.op = GateOp.or := by
    intro g hg
    simpa using (mono g hg).1
  have a := pointwise x first i anchor
  have b := pointwise y p i (products p hp)
  have h := separates i hi
  by_cases small : i < 52
  · simp only [small, if_true, decide_true] at a b h ⊢
    have le := readOrder (propagate C.gates ok (orderPorts ports _ _ _ _ i a b)) C.output
    change C.eval (inputs ports first p i) ≤ C.eval (inputs ports x y i) at le
    exact (Bool.le_iff_imp.mp le) h
  · simp only [small, if_false, decide_false] at a b h ⊢
    have le := readOrder (propagate C.gates ok (orderPorts ports _ _ _ _ i a b)) C.output
    change C.eval (inputs ports x y i) ≤ C.eval (inputs ports first p i) at le
    rw [h] at le
    cases hv : C.eval (inputs ports x y i) with
    | false => rfl
    | true =>
      rw [hv] at le
      exact Bool.noConfusion (Bool.le_iff_imp.mp le rfl)"""
    if checkpoint in (147, 148):
        # Check the cardinality and uniqueness of the covered columns in Lean.
        count = 119 if checkpoint == 147 else 44
        prop = '(' + prop + f""") ∧
    (blocks.flatMap (fun row => row.2.2.2)).length = {count} ∧
    (blocks.flatMap (fun row => row.2.2.2)).Nodup"""
        body = '\n'.join('  ' + line for line in proof.splitlines())
        proof = '  constructor\n  ·\n' + body + '\n  · decide'
    statement = ''.join(f'let {n} : {t} := {v}\n' for n,t,v in definitions) + prop+'\n'
    source = imports.rstrip() + '\n\nnamespace PEqualNP.Research\n\n'
    source += ''.join(f'private def {n} : {t} := {v}\n\n' for n,t,v in definitions)
    source += extra_source
    source += f'set_option maxRecDepth 8000 in\nset_option maxHeartbeats 8000000 in\ntheorem {name} :\n    {prop} := by\n{proof}\n\nend PEqualNP.Research\n'
    replay_source(source, left | right, set(records), uniform=checkpoint in (128, 134, 136, 139, 140, 147, 148))
    (ROOT / 'statements' / (name+'.txt')).write_text(statement)
    (ROOT.parent / 'lean/PEqualNP/Research' / (name+'.lean')).write_text(source)
    print('independent / dependent / distinct',len(left),len(right),sum(hist.values()))
    print('source records / selected records / product floors',len(records),len({i for i,_ in assignments}),sorted(hist.items()))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--checkpoint', choices=sorted(CASES), default=126, type=int)
    main(parser.parse_args().checkpoint)
