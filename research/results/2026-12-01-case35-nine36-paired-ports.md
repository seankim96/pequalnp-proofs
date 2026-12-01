# L-meta-2625 · checkpoint 122 · unguarded OR(9,36)

The fork parent is e18f769e9a846eb49eb9ec8b3a4899554b3eba7f (checkpoint 121). The project map generated at 2026-12-01T10:20:35.390Z lists 2625 as a conjecture. The desk paused new assignments and reported zero holdings. No lease was issued. The account had 167 prepared or historical branch heads and no open upstream PR. PRs #7762 and #8170 were both merged with ACCEPTED checker feedback.

## Restricted circuit exclusion

Fix case 35 and the gate prefix in the SAT command below, ending in the third OR with operands (9,36) and mask zero. For the inherited sixth ordinary AND frontier assume exactly 19 AND gates reading wire 32, ten ordinary AND gates and at most 19 suffix OR gates. Before discovery there were 208 independent and 48 dependent candidate products. The two sets share 34 products, giving 222 distinct products and 95 maximal representatives. Grouped discovery ran with four workers, four representatives per initial group, and bisection of failed groups. Integer certificate replay on the 52 positive and 468 negative test rows leaves both candidate sets empty. Of 42 certificates, 25 require at least 20 suffix OR gates and 17 require at least 21. The weighted fallback had zero remaining models. Exact minimum cover search with a 180-second wall budget found 41 of the 42 certificates sufficient, omitting line 38.

Separately, CaDiCaL received the exact same prefix with at least 19 guard reads, a 180-second budget and all positives. It returned UNKNOWN at 59 encoded rows, zero decoded candidates. The unrestricted 63-gate circuit question remains open.

## Paired exceptional ports

For a finite simple undirected port graph with nonnegative integral weights, a selection is feasible when each selected port is adjacent to at most one other selected port. For adjacent live ports u,v, the new theorem characterizes *all* achievable weights of feasible selections containing both. Erasing the two ports takes such selections to feasible sets outside their closed neighborhoods, and adjoining both ports gives the converse with a weight increment of w(u)+w(v). This is the paired branch of the exact recurrence used below. The Lean theorem has no assumption about this instance's 520 test rows and does not establish a circuit lower bound by itself.

On each of the 42 actual certificate graphs (28 to 33 ports), compute the maximum weight, multiplicity and least witness mask at each feasible cardinality. The three disjoint branches omit the pivot, select it alone among its neighbors, or pair it with one chosen neighbor. Independent enumeration in vertex order reproduces every entry. Maximum feasible cardinality is 2 on 11 graphs, 3 on 11, 4 on 17, and 5 on 3. Refining the trace loss for up to two exceptional ports preserved all 42 original charges. Discovery and replay each had a 480-second wall budget.

For each missing pair, partition the 468 negative rows by constant port values. Synthetic port selections also restrict the rows to guard false. In each fiber with at least 65 rows find a maximum conflict-free subset by connected components and memoized inclusion/exclusion. A 65-row witness adds a checked incompatibility edge. A 129-row unary witness can retire a port. Each fiber search had a 15,000-state budget. Over-budget results are UNKNOWN. Discovery and byte-identical replay each had a 420-second wall budget.

Across the 42 graphs there were 495 missing pair occurrences. We found 46 certificates with 65-row witnesses (one synthetic pair (45,46) per graph and four ordinary pairs (10,12), (11,23), (12,27), (12,17)). The other 449 pairs have no fiber with a 65-row witness. This rules out this witness criterion only. No eligible unary fiber reached 129 rows, no port retired, and no fiber search returned UNKNOWN. The search expanded 1,122,799 states in total for one pass. We ran the original integer verifier on each amended certificate. On ledger line 18 the charge increased from 543 to 585 at 137 rows and width 2245. Both charges round to the same suffix OR floor of 20. The other 41 charges and every integer gate floor were unchanged. An additional deterministic brute-force check compared both graph algorithms on 200 graphs of orders 0 through 10.

## Successor checkpoint

Appending the 42 original verified ranks gives 11,105 archived ranks and moves the parent column census from 1609 covered, 976 residual and 855 maximal to 1611 covered, 974 residual and 854 maximal. Previously closed columns stay closed under rank addition. The next unfinished third OR is (10,36), mask zero, with 174 independent and 28 dependent products, 189 distinct and 99 maximal. The archive digests below are on uncompressed contents.

## Checker and publication

The pinned Lean 4.36.0 checkout used base 28164b458838a782a295f813b2160036f737cbe7. Its checker, definitions and toolchain agree with observed upstream 06ffef74ecbdb540e5f68a4e440946531f7e98ac. The research lemma has no matching desk unit or offered reduction. Single-file fork commit: 277b94182011b35a1b1a38590a9ce74b15baa0a3.

```text
ACCEPTED (check): PEqualNP.Research.PlaneExceptionalPairedPorts; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2148 constants of [PEqualNP.Defs.Base, PEqualNP.Defs.Classes, PEqualNP.Defs.CircuitLowerBounds, PEqualNP.Defs.MetaComplexity, PEqualNP.Defs.MetaComplexityLocal, PEqualNP.Defs.MetaComplexitySparse, PEqualNP.Defs.MetaComplexityMinimal, PEqualNP.Defs.MetaComplexityLgp, PEqualNP.Defs.MetaComplexityLgpMono, PEqualNP.Defs.BinaryCircuit, PEqualNP.Defs.MetaComplexityCoverCircuit, PEqualNP.Defs.ProofComplexity, PEqualNP.Defs.ProofComplexityLin, PEqualNP.Defs.ProofComplexityLinK, PEqualNP.Defs.ProofComplexityLift, PEqualNP.Defs.ProofComplexityResK, PEqualNP.Defs.ProofComplexityRestrict, PEqualNP.Defs.ProofComplexityBit, PEqualNP.Defs.ProofComplexityPC, PEqualNP.Defs.ProofComplexityMoment, PEqualNP.Defs.ProofComplexityChain, PEqualNP.Defs.ProofComplexityGeneral, PEqualNP.Defs.Search, PEqualNP.Defs.SearchQ, PEqualNP.Defs.SearchQTree, PEqualNP.Defs.SearchCP, PEqualNP.Defs.SearchRUP, PEqualNP.Defs.SearchQSyn, PEqualNP.Defs.SearchSoS, PEqualNP.Defs.Gct, PEqualNP.Defs.Oracle, PEqualNP.Defs.Algebraic, PEqualNP.Defs.Expanders, PEqualNP.Defs.RiffleRank, PEqualNP.Defs.TimeAlt, PEqualNP.Defs.CoverPromise, PEqualNP.Defs.SingleLevel, PEqualNP.Defs.DeMorganFormula, PEqualNP.Defs.MetaComplexityTypedRank, PEqualNP.Defs.Pebble, PEqualNP.Defs.Subdivision, PEqualNP.Defs.AndCountCircuit, PEqualNP.Defs.PebbleThreeWay, PEqualNP.Defs.CoLevel, PEqualNP.Defs.Peelable, PEqualNP.Defs.NestedCoverCircuit, PEqualNP.Defs.LiteralPartition, PEqualNP.Defs.MinimumComplex, PEqualNP.Defs.PendantBit, PEqualNP.Defs.BorrowedCoverCircuit, PEqualNP.Defs.LineDegree, PEqualNP.Defs.CircuitMoves, PEqualNP.Defs.LowMerge, PEqualNP.Defs.NewLowMerge, PEqualNP.Defs.AffinePlane, PEqualNP.Defs.EdgeOwnership, PEqualNP.Defs.PencilGate, PEqualNP.Defs.BlindGate, PEqualNP.Defs.BicliqueBlockCost, PEqualNP.Defs.SharingOrder, PEqualNP.Defs.NotPremium, PEqualNP.Defs.NotBracket, PEqualNP.Defs.PairShadow, PEqualNP.Defs.SplitCount, PEqualNP.Defs.InvisibleWire, PEqualNP.Defs.SharedOr, PEqualNP.Defs.CleanedNonEdge, PEqualNP.Defs.MergeCost, PEqualNP.Defs.CarriedProduct, PEqualNP.Defs.TopForm, PEqualNP.Defs.SyntacticMultilinear, PEqualNP.Defs.TopFormNames, PEqualNP.Defs.HeptadCover, PEqualNP.Defs.ReadK, PEqualNP.Defs.GenericRejection, PEqualNP.Defs.CrossAnd, PEqualNP.Defs.ReadKJoin, PEqualNP.Defs.SharedBlockCost, PEqualNP.Defs.ReadTwo, PEqualNP.Defs.LratEncoding, PEqualNP.Defs.Core, PEqualNP.Defs.PointTypes, PEqualNP.Defs.FactorSubst, PEqualNP.Defs.TwoColour, PEqualNP.Defs.Represents, PEqualNP.Defs.BranchingProgram, PEqualNP.Defs.SyntacticFold, PEqualNP.Defs.TensorRank, PEqualNP.Defs.FoldExtra, PEqualNP.Defs.Silent, PEqualNP.Defs.UniformTemplate, PEqualNP.Defs.ComparatorBank, PEqualNP.Defs.ReadOnceFormula, PEqualNP.Defs, PEqualNP.Research.PlaneExceptionalPairedPorts]
PlaneExceptionalPairedPorts 95 verified source hashes
floor histogram [(20, 25), (21, 17)]
independent, dependent, union, maximal 0 0 0 0 ebe7756f385380f23d70619608cbafa1fd4d9ce7a400a8971741453056c0f544
products / available certificates / minimum 222 42 41
one-based lines across the supplied ledgers [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 39, 40, 41, 42]
case 35 with AND(15,27) then AND(17,26) then AND(13,26) then AND(13,27) then OR(2,6) then AND(1,24) then AND(15,32) then AND(25,32) then AND(0,17) then AND(0,23) then AND(0,25) then OR(17,19) then OR(20,24) then OR(39,40) then AND(7,41) then AND(3,15) then OR(12,42) then OR(9,36) with at least 19 ANDs reading wire 32: UNKNOWN, 59 encoded rows, 0 decoded candidates
```

## Reproduction

Start in the research branch root with the existing Python research dependencies and CADICAL set to the CaDiCaL executable. For the checker use the project-pinned Lean and Lake on PATH. The census command also replays historical zero-residue cases.

```sh
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen OR 9 36 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --witness /tmp/circuit122.txt --solver "$CADICAL"

set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
f=$r/case35-h19-9-36-mask0-postmask-frontier-121.json.gz
h=7890c696f25510a4de1a64e465f98f61251fe9046324061cbe14448848f5c971
p=research/order3_case35_grouped_prefix_frontier.py
s=$r/case35-h19-9-36-mask0
python -u "$p" discover "$f" "$h" "$s-grouped-122.jsonl.gz" --pair 9 36 --mask 0 >/tmp/disc122
python -u "$p" verify "$f" "$h" "$s-grouped-122.jsonl.gz" --pair 9 36 --mask 0 --output /tmp/left122.gz >/tmp/ver122
h=$(gzip -dc /tmp/left122.gz|sha256sum|cut -d" " -f1)
python -u "$p" weighted /tmp/left122.gz "$h" "$s-weighted-122.jsonl.gz" --pair 9 36 --mask 0 >/tmp/wgt122
python -u "$p" verify /tmp/left122.gz "$h" "$s-weighted-122.jsonl.gz" --pair 9 36 --mask 0 --output /tmp/last122.gz >/tmp/end122

set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONPATH=research
s=research/results/case35-h19-9-36-mask0
f=$s-grouped-122.jsonl.gz
h=$(gzip -dc "$f" | sha256sum | cut -d' ' -f1)
timeout 480 python -u research/order3_case35_paired_port_profile.py "$f" "$h" "$s-paired-ports-122.json.gz"
timeout 480 python -u research/order3_case35_paired_port_profile.py "$f" "$h" "$s-paired-ports-122.json.gz" --replay

set -eu
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1 PYTHONPATH=research
s=research/results/case35-h19-9-36-mask0
f=$s-grouped-122.jsonl.gz
h=$(gzip -dc "$f" | sha256sum | cut -d' ' -f1)
timeout 420 python -u research/order3_case35_exact_port_pairs.py "$f" "$h" "$s-paired-ports-122.json.gz" "$s-port-edges-122.json.gz" --nodes 15000
timeout 420 python -u research/order3_case35_exact_port_pairs.py "$f" "$h" "$s-paired-ports-122.json.gz" "$s-port-edges-122.json.gz" --nodes 15000 --replay

set -eu
r=research/results
s=$r/case35-h19-9-36-mask0
export PYTHONPATH=research OPENBLAS_NUM_THREADS=1
python -u research/order3_case35_extend_masked_frontier.py "$r/case35-h19-postmask-ranks-121.json.gz" "d79ae9a7a17f9092a8f737b50f896886384b0bc0a703e5e84bc83bfe356517ec" 122 "$r" --case 19 36 1 --case 14 19 3 --case 16 19 3 --case 18 19 3 --case 19 23 3 --case 19 42 1 --case 19 43 1 --case 19 44 1 --case 36 42 0 --case 36 43 0 --case 36 44 0 --case 42 43 0 --case 43 44 0 --case 0 19 2 --case 1 19 2 --case 2 19 2 --case 3 19 2 --case 4 19 2 --case 5 19 2 --case 6 19 2 --case 8 19 2 --case 9 19 2 --case 10 19 2 --case 11 19 2 --case 13 19 2 --case 14 19 2 --case 15 19 2 --case 15 19 3 --case 16 19 2 --case 18 19 2 --case 19 20 1 --case 19 21 1 --case 19 22 1 --case 19 23 1 --case 19 24 1 --case 19 25 1 --case 19 25 3 --case 19 26 1 --case 19 27 1 --case 19 30 1 --case 19 31 1 --case 19 33 1 --case 19 37 1 --case 19 38 1 --case 0 43 0 --case 1 43 0 --case 2 36 0 --case 2 43 0 --case 3 36 0 --case 4 36 0 --case 4 43 0 --case 5 36 0 --case 5 43 0 --case 6 36 0 --case 6 43 0 --case 8 36 0 --case 8 43 0 --case 9 36 0 --skip-empty --ledger "$s-grouped-122.jsonl.gz" --ledger "$s-weighted-122.jsonl.gz" >/tmp/all122

timeout 180 python research/order3_case35_masked_certificate_cover.py "$s-postmask-frontier-121.json.gz" 7890c696f25510a4de1a64e465f98f61251fe9046324061cbe14448848f5c971 "$s-grouped-122.jsonl.gz" "$s-weighted-122.jsonl.gz" --case 9 36 0
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneExceptionalPairedPorts.lean research/statements/PlaneExceptionalPairedPorts.txt check
```

```text
e3570ad4f3d209fba4fe828206917dd5a74e1d4549cf1bb6e3f73131e195d8ea  case35-h19-10-36-mask0-postmask-frontier-122.json.gz
9270665d9b7f70ec116d0a025b2491347a6e585ec3152294c7aa65bb24413316  case35-h19-9-36-mask0-grouped-122.jsonl.gz
76149f987452f0c66bfdfff486dba9cb5e23e72e8ea2f7365082524114c474b4  case35-h19-9-36-mask0-paired-ports-122.json.gz
dce36d975d30195458b9acda90629d06942208ce3b3adbb9e053df34341b5883  case35-h19-9-36-mask0-port-edges-122.json.gz
e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855  case35-h19-9-36-mask0-weighted-122.jsonl.gz
8c70d7e0e81fe9ad00bd9b689a1258171830d1a217684146eb697ab94b7f3102  case35-h19-postmask-ranks-122.json.gz
```
