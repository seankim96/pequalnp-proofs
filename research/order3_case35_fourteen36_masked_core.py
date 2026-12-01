"""Find and certify an irredundant suite for the masked (14,36) certificate catalog."""
from pathlib import Path
import gzip
import json

from order3_case35_grouped_prefix_frontier import frontier, verify
from order3_case35_signed_witness_table import BASE, numeral, supplies

ROOT = Path(__file__).resolve().parent
STEM = 'case35-h19-14-36-mask1-'
NAME = 'PlaneCase35Fourteen36MaskedCore'


def lean_list(items):
    return '[\n  ' + ',\n  '.join(items) + ']'


def main():
    results = ROOT / 'results'
    left, right = frontier(results / (STEM + 'postmask-frontier-131.json.gz'),
                           '076d336897ff5c1191940294f32390d3e617e26e8254b2d498d50aef48f2ce8c')
    targets = sorted(left | right)
    pools = {}
    for mode in ('grouped', 'weighted'):
        with gzip.open(results / (STEM + mode + '-132.jsonl.gz')) as data:
            for line in data:
                a, b, floor = verify(json.loads(line))
                if floor >= 20:
                    pools[a, b] = max(pools.get((a, b), 0), floor)
    anchor, guard = BASE[3] & BASE[15], BASE[32]

    def accepts(pair, target):
        return all(any(supplies(w, col, guard) for w in pair) for col in (anchor, target))

    hits = {t: frozenset(pair for pair in pools if accepts(pair, t)) for t in targets}
    if not targets or not all(hits.values()):
        raise ValueError('catalog does not cover the complete parent frontier')
    signatures = set(hits.values())
    minimal = {s for s in signatures if not any(v < s for v in signatures)}
    core = sorted(min(t for t in targets if hits[t] == s) for s in minimal)
    floors = [max(pools[p] for p in hits[t]) for t in targets]
    print('targets / pools / signatures / irredundant tests', len(targets), len(pools),
          len(signatures), len(core))
    print('best suffix OR floors', {k: floors.count(k) for k in sorted(set(floors))})
    # Cross-check the implication and all omission witnesses independently by enumeration.
    masks = {t: sum(1 << i for i, pair in enumerate(pools) if pair in hits[t]) for t in targets}
    failing_omissions = set()
    total_passing = 0
    for menu in range(1 << len(pools)):
        missed = [q for q in core if not menu & masks[q]]
        passes = all(menu & mask for mask in masks.values())
        if passes != (not missed):
            raise ValueError('suite equivalence failed')
        total_passing += passes
        if len(missed) == 1:
            failing_omissions.add(missed[0])
    if failing_omissions != set(core):
        raise ValueError('an omission has no witness')
    print('menus checked / full covers / witnessed omissions',
          1 << len(pools), total_passing, len(failing_omissions))
    defs = [
        ('pack', 'List Nat → Nat', 'fun ds => ds.foldl (fun n d => n * 4503599627370496 + d) 0'),
        ('guard', 'Nat', numeral(guard)), ('anchor', 'Nat', numeral(anchor)),
        ('dom', 'Nat → Nat → Bool',
         'fun x y => ((x &&& y &&& 4503599627370495) == (y &&& 4503599627370495)) && (((x &&& y) >>> 52) == (x >>> 52))'),
        ('supplies', '(Nat × Nat) → Nat → Bool',
         'fun r p => dom r.1 p || dom (r.1 &&& guard) p || dom r.2 p || dom (r.2 &&& guard) p'),
        ('accepts', '(Nat × Nat) → Nat → Bool', 'fun r p => supplies r anchor && supplies r p'),
        ('catalog', 'List (Nat × Nat)', lean_list(f'({numeral(a)}, {numeral(b)})' for a,b in pools)),
        ('targets', 'List Nat', lean_list(map(numeral, targets))),
        ('core', 'List Nat', lean_list(map(numeral, core))),
        ('signature', 'Nat → List (Nat × Nat)', 'fun p => catalog.filter (fun r => accepts r p)'),
        ('covers', 'List (Nat × Nat) → List Nat → Prop',
         'fun menu tests => ∀ p ∈ tests, ∃ r ∈ menu, accepts r p = true')]
    prop = f'''targets.length = {len(targets)} ∧ core.length = {len(core)} ∧ core.Nodup ∧
    (∀ menu : List (Nat × Nat), (∀ r ∈ menu, r ∈ catalog) →
      (covers menu targets ↔ covers menu core)) ∧
    (∀ q ∈ core, ∃ menu : List (Nat × Nat), (∀ r ∈ menu, r ∈ catalog) ∧
      covers menu (core.erase q) ∧ ¬ covers menu targets) ∧
    ∀ suite : List Nat, (∀ p ∈ suite, p ∈ targets) →
      (∀ menu : List (Nat × Nat), (∀ r ∈ menu, r ∈ catalog) →
        covers menu suite → covers menu targets) → {len(core)} ≤ suite.length'''
    proof = '''  have sub : ∀ q ∈ core, q ∈ targets := by decide
  have liftHit : ∀ p ∈ targets, ∃ q ∈ core,
      ∀ r ∈ catalog, accepts r q = true → accepts r p = true := by decide
  have separate : ∀ q ∈ core, ∀ p ∈ core, p ≠ q →
      ∃ r ∈ catalog, accepts r q = false ∧ accepts r p = true := by decide
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_⟩
  · intro menu inside
    constructor
    · intro h q hq
      exact h q (sub q hq)
    · intro h p hp
      obtain ⟨q, hq, lifts⟩ := liftHit p hp
      obtain ⟨r, hr, hit⟩ := h q hq
      exact ⟨r, hr, lifts r (inside r hr) hit⟩
  · intro q hq
    let menu := catalog.filter (fun r => !(accepts r q))
    refine ⟨menu, fun r hr => (List.mem_filter.mp hr).1, ?_, ?_⟩
    · intro p hp
      have distinct : core.Nodup := by decide
      have mem := (List.Nodup.mem_erase_iff distinct).mp hp
      obtain ⟨r, hr, miss, hit⟩ := separate q hq p mem.2 mem.1
      exact ⟨r, List.mem_filter.mpr ⟨hr, by simp [miss]⟩, hit⟩
    · intro h
      obtain ⟨r, hr, hit⟩ := h q (sub q hq)
      have miss := (List.mem_filter.mp hr).2
      simp [hit] at miss
  · intro suite inside sufficient
    have different : ∀ q ∈ core, ∀ p ∈ targets, signature q ≠ signature p →
        ∃ r ∈ catalog, accepts r q = false ∧ accepts r p = true := by decide
    have distinct : (core.map signature).Nodup := by decide
    have incl : ∀ s ∈ core.map signature, s ∈ suite.map signature := by
      intro s hs
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hs
      apply Classical.byContradiction
      intro absent
      let menu := catalog.filter (fun r => !(accepts r q))
      have passes : covers menu suite := by
        intro p hp
        have ne : signature q ≠ signature p := fun eq =>
          absent (List.mem_map.mpr ⟨p, hp, eq.symm⟩)
        obtain ⟨r, hr, miss, hit⟩ := different q hq p (inside p hp) ne
        exact ⟨r, List.mem_filter.mpr ⟨hr, by simp [miss]⟩, hit⟩
      obtain ⟨r, hr, hit⟩ := sufficient menu (fun _ h => (List.mem_filter.mp h).1)
        passes q (sub q hq)
      have miss := (List.mem_filter.mp hr).2
      simp [hit] at miss
    have bound := distinct.length_le_of_subset incl
    have size : core.length = CORE_SIZE := by decide
    simpa only [List.length_map, size] using bound'''.replace('CORE_SIZE', str(len(core)))
    source = 'import Init\n\nnamespace PEqualNP.Research\n\n'
    source += ''.join(f'private def {n} : {t} := {v}\n\n' for n,t,v in defs)
    source += f'set_option maxRecDepth 12000 in\nset_option maxHeartbeats 16000000 in\ntheorem {NAME} :\n  {prop} := by\n{proof}\n\nend PEqualNP.Research\n'
    stmt = ''.join(f'let {n} : {t} := {v}\n' for n,t,v in defs) + prop + '\n'
    (ROOT.parent / 'lean/PEqualNP/Research' / (NAME + '.lean')).write_text(source)
    (ROOT / 'statements' / (NAME + '.txt')).write_text(stmt)


if __name__ == '__main__':
    main()
