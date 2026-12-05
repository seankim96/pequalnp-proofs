# L-meta-2625 · Case 35 at OR ranks (14,214)

Research parent a89efb00234dcdc39f2e7a9ec6270f80b5953766. The [07:28 KST project export](https://data.pequalnp.com/data/map/program/meta_complexity.6e2b153e4051.json) on December 6 still listed 2625 as a conjecture. The desk paused assignments and reported zero leases held. PRs [7762](https://github.com/open-goat/pequalnp-proofs/pull/7762) and [8170](https://github.com/open-goat/pequalnp-proofs/pull/8170) were merged with acceptance comments. There were no open PRs by seankim96.

## Circuit constraints and branch exhaustion

Fix the Case 35 prefix of 17 gates, 19 guard reads in total and a suffix with 20 ORs, 17 guard-reading ANDs and 9 ordinary ANDs. Fix the first two OR grants to joins of wires (36,37) and (0,11). Between ORs the screening model allows arbitrary conjunctions of the bank. The independent certificate replay reconstructs the canonical menus on all 52 positive and 468 negative tests.

| Prefix ranks | Next choices | Surviving ranks | Evasion CNF variables / clauses | Verdict |
|---|---:|---|---:|---|
| 14,214 | 4,288 | 2640 | 6,093 / 58,526 | UNSAT after blocking 2640 |
| 14,214,2640 | 4,368 | none | 5,441 / 56,414 | UNSAT with no blocked entry |

The control fixing rank 2640, the join of wires 13 and 42, was SAT at the parent and its returned model satisfied all clauses. It passed that filter. Its entire continuation menu then failed. Both UNSAT results passed the pinned Lean Std LRAT checker. Re-running both enumerations and both full certificate replays reproduced the saved outputs. All eight regression tests passed. Budgets were 150 seconds per enumeration node, 10,000 nodes per clique search, 120 seconds per CaDiCaL invocation and 90 seconds per LRAT replay. Timeouts count as UNKNOWN; none occurred.

## Why many third choices consume too many ORs

Each of eleven certificates identifies 19 positive rows and one negative pivot on the 45-wire bank. On any two different listed positives, all the old wires true on both are also true on the pivot. Give a separator any number of additional input columns. Assume that, for at least one certificate, each extra column true on two of its positives is also true on its pivot. Then the extended rows retain this pairwise intersection property. Tracing a monotone fan-in-two separator on the pivot forces at least 18 OR gates. The theorem permits arbitrary AND gates and reuse of intermediate outputs.

When the extra input is the proposed third OR, only 17 ORs remain. Checking the union of the eleven single-pivot certificates against the ordered menu excludes **4,039 distinct choices out of 4,288**. The surviving wire (13,42) is false on each selected pivot and true on exactly two of the 19 flags in each packing. It therefore breaks every one of these eleven packings. The full packing ledger uses further joint-pivot certificates. The isolated control and the fourth-stage query account for the last parent survivor. These results close this fixed branch. The unrestricted 63-gate assignment remains open.

The earlier transfer witnesses also eliminate (14,771,2030) and (14,792,2030). The remaining frontier at first rank 14 has 220 second ranks and 1,988 paths, including 807 representatives and 1,181 conditional transfers. Resume at **(14,220,2648)**.

## Replay

Use the archive root and the pinned Lean 4.36.0 binaries on PATH.

```sh
p=research/results
python research/order3_case35_r214_packed_extensions.py
python research/order3_case35_twenty_or_continuations.py --parent "$p/case35-first14-frontier-231.json" --representatives "$p/case35-first14-reps-231.json" --root 214 --count 1000 --seconds 150 --verify "$p/case35-first14-r214-fourths-232.json"
for level in parent fourths; do
  python research/order3_case35_r171_certify.py "$p/case35-first14-r214-$level-232.json" | cmp - "$p/case35-first14-r214-$level-proofs-232.jsonl"
done
python -m unittest discover -s research -p 'test_order3_case35*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35R214PackedExtensions.lean research/statements/PlaneCase35R214PackedExtensions.txt check
```

The pinned project checker returned **ACCEPTED (check)** for PlaneCase35R214PackedExtensions against the archived auxiliary statement. The kernel rechecked 2,188 constants using propext, Quot.sound and Classical.choice. The manifest matched the single submission file and all 94 definitions files. The checker, pinned configuration and definitions matched upstream commit 700f38a0cbcea7db5bbb8205e49535610fb94fa9. Verified source SHA-256: 9182da0c8c4c5110fe4e5f577c36a2769eff8ba0692a8a43a940da12773b5a69. The one-file fork branch is research/l-meta-2625-r214-packed-extensions. The desk issued no lease or submission for this auxiliary result.
