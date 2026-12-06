# L-meta-2625 · Case 35, first OR ranks (14,367)

The unrestricted question is whether a monotone fan-in-two circuit of at most 63 gates computes the incidence predicate. This record eliminates the two-grant prefix below in the fixed Case 35 inventory.

## Search and certificate replay

Fix the 17-gate prefix and 19 total guard reads. The suffix has 20 ORs, 17 guard-reading ANDs and 9 ordinary ANDs. In canonical order on the 52 positive and 468 negative test rows, the first two grants are OR(36,37) and OR(16,42). The screening model allows free conjunctions between OR grants. Every reported UNSAT verdict concerns an evasion CNF in that relaxation. Its block list contains exactly the named survivors, each checked separately with a satisfiable fixed-grant control.

| Fixed OR ranks | Choices screened | Surviving next ranks |
|---|---:|---|
| 14,367 | 4,115 | 2866, 2940, 2944, 3224, 3231, 3233, 3235, 3539, 3546, 3621, 3635 |
| 14,367, followed by each of those 11 ranks | 47,018 total | 2944 → 3695 and 3539 → 2944 |
| 14,367,2944,3695 | 4,368 | none |
| 14,367,3539,2944 | 4,368 | none |

The pinned Lean Std LRAT checker verified all 14 evasion queries. The final two CNFs each have 4,733 variables and 53,783 clauses. The 13 fixed-grant controls returned SAT and their models passed clause checks. Budget per enumeration node was 150 seconds, per clique search 10,000 nodes, per SAT query 120 seconds, and per LRAT replay 90 seconds. No node timed out. A timeout is UNKNOWN.

Updating the previous frontier closed 11 representative paths and 22 paths transferred to them by the existing dominance checks. Second ranks 367 and 412 leave the frontier. For first rank 14, 217 second ranks and 1,947 paths remain, including 793 representatives and 1,154 conditional transfers. Next representative: **(14,372,2507)**.

## Why the two terminal branches agree

Starting with the same 45-wire bank, (2944,3695) first adds OR(14,21) and then OR(4,13). The path (3539,2944) adds those same grants in reverse order. The full 520-bit words agree after exchanging wire addresses 45 and 46, and both fifth-grant menus agree term for term.

The companion theorem gives an exact suffix translation for every input, every pair of adjacent bank wires and every circuit in the project model. Exchange the two addresses in every gate input and in the output address. The translated circuit has the same gate count and the same monotone fan-in-two status, and its output on the swapped bank agrees with the original output. Its proof allows arbitrary subsequent gates, fan-out, repeated reads and out-of-range reads. This establishes the equivalence used here without inferring it from sample agreement. The branch elimination still uses the separate LRAT certificates. The full 63-gate question remains open.

## Reproduction

With the repository-pinned Lean 4.36.0 toolchain on PATH, run from the archive root:

```sh
p=research/results
python research/order3_case35_r367_swap.py
python research/order3_case35_twenty_or_continuations.py --parent "$p/case35-first14-frontier-233.json" --representatives "$p/case35-first14-reps-233.json" --root 367 --count 1000 --seconds 150 --verify "$p/case35-first14-r367-fourths-234.json"
python research/order3_case35_twenty_or_continuations.py --expand "$p/case35-first14-r367-fourths-234.json" --count 1000 --seconds 150 --verify "$p/case35-first14-r367-fifths-234.json"
for level in parent fourths fifths; do
  python research/order3_case35_r171_certify.py "$p/case35-first14-r367-$level-234.json" | cmp - "$p/case35-first14-r367-$level-proofs-234.jsonl"
done
python -m unittest discover -s research -p 'test_order3_case35*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35IndependentGrantSwap.lean research/statements/PlaneCase35IndependentGrantSwap.txt check
```

All enumeration ledgers reproduced, all 14 certificate records reproduced byte for byte, and all eight regression tests passed. The upstream revision used was 0ead441d38d794202eb6cba9261e4e593aae8df9. The project desk reported paused with no lease held. The single-file fork branch is research/l-meta-2625-independent-grant-swap.

The repository checker returned **ACCEPTED (check)** against the archived auxiliary statement. The kernel rechecked 2,160 constants. The manifest matched the single submitted Lean file and all 94 definitions files. Its SHA-256 for the submitted file was 599dc34e5796e16fea192833bcc503b8d91db5e01e19563f7cfd8493b4877d1d.
