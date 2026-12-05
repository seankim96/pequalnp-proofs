# L-meta-2625 · Case 35 at OR ranks (14,209)

Resume point aa591b5e23918355d0771c67ea727fe6e13e859b. The [December 6 06:24 KST export](https://data.pequalnp.com/data/map/program/meta_complexity.3cd97d0819d4.json) classifies unit 2625 as a conjecture. The desk paused assignments and reported zero leases held. The two [previous](https://github.com/open-goat/pequalnp-proofs/pull/7762) [PRs](https://github.com/open-goat/pequalnp-proofs/pull/8170) were merged and had acceptance comments. No open upstream PR by seankim96 was found. This is auxiliary work on the fork.

## Fixed case and verdict

Fix the 17-gate Case 35 prefix, 19 total guard reads and a suffix inventory of 20 OR gates, 17 guard-reading ANDs and 9 ordinary ANDs. The first two ORs are (36,37) and (11,42). Enumeration grants free conjunctions between ORs and uses the existing canonical menu on the 52 positive and 468 negative tests.

| Next OR | Parents | Menu entries across parents | Entries passing this stage |
|---|---:|---:|---:|
| Third | 1 | 4,364 | 15 |
| Fourth | 15 | 67,842 | 2 |
| Fifth | 2 | 9,812 | 0 |

The only prefixes reaching the fifth stage were (14,209,3075,4000) and (14,209,3759,3151). Each generated 4,906 fifth choices. Their ordered menus and enumeration digests coincide. Counts in the table are per parent and include that overlap.

All 18 evasion CNFs were UNSAT after blocking the specified survivors, and the pinned Lean Std LRAT checker verified all 18 certificates. For the 17 blocked entries (15 third and 2 fourth), separate fixed-word controls were SAT, and their returned assignments satisfied every clause. These models witness passage through the corresponding filter. Both final queries had empty block lists. This closes the fixed second rank 209. Conditional transfers already present in the preceding ledger remove 30 other paths, including all outstanding paths at second rank 406.

Limits were 150 seconds per enumeration node, 10,000 clique nodes per packing attempt, 120 seconds per CaDiCaL query and 90 seconds per Lean LRAT replay. Timeouts are UNKNOWN. The 18 enumerations and 18 proof replays completed; the SAT controls had no timeout. Re-running the fourth/fifth enumeration and all 18 certificate records reproduced their archived results. Eight regression tests passed.

## A single-pivot lower bound for 3,699 fourth grants

Fix the third grant of rank 2711, the OR of wires 8 and 13. In the resulting 46-wire bank, negative pivot 48 contains the common input bits of each pair of the 18 flags in this order:

    49 46 43 37 35 31 27 20 29 18 16 15 14 17 28 11 5 30

Give a separator a new input at index 46, representing the prospective fourth OR. The packing survives whenever this input is true at pivot 48 or true on at most one of the 18 flags. Under that hypothesis the single-file Lean theorem proves that a fan-in-two monotone circuit accepting these flags and rejecting the pivot needs at least **17 further OR gates**, even with arbitrary AND gates and reuse of wires. The fixed suffix has **16 ORs** left after the fourth grant. The independent bank reconstruction counts 3,699 of 4,448 fourth choices satisfying this hypothesis. The other 749 choices at this parent were eliminated by the other packing certificates. The unrestricted 63-gate question remains open.

The preceding research ledger had 2,036 paths under first rank 14. The new ledger has 1,991 paths at 221 second ranks, comprising 808 representatives and 1,183 conditional transfers. Next representative: **(14,214,2640)**.

## Replay

Start at the archive root with the pinned Lean 4.36.0 binaries on PATH.

```sh
p=research/results
python research/order3_case35_r209_fourth_packing.py
python research/order3_case35_twenty_or_continuations.py --parent "$p/case35-first14-frontier-230.json" --representatives "$p/case35-first14-reps-230.json" --root 209 --count 15 --seconds 150 --verify "$p/case35-first14-r209-fourths-231.json"
python research/order3_case35_twenty_or_continuations.py --expand "$p/case35-first14-r209-fourths-231.json" --count 2 --seconds 150 --verify "$p/case35-first14-r209-fifths-231.json"
for level in parent fourths fifths; do
  python research/order3_case35_r171_certify.py "$p/case35-first14-r209-$level-231.json" | cmp - "$p/case35-first14-r209-$level-proofs-231.jsonl"
done
python -m unittest discover -s research -p 'test_order3_case35*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35R209FourthOrPacking.lean research/statements/PlaneCase35R209FourthOrPacking.txt check
```

The pinned project checker returned **ACCEPTED (check)** for the auxiliary theorem PlaneCase35R209FourthOrPacking against the recorded statement. The kernel rechecked 2,188 constants with propext, Quot.sound and Classical.choice. The manifest matched the submitted file and all 94 definitions files. The checker, configuration and definitions matched upstream commit 51334438743c5da3bf1f8ef3c0e07b59bd32a9a6. Source SHA-256: 0a049c833f355d4e4fc5384470f58e7c65bf96daf168d93b767661b712c30520. The one-file fork branch is research/l-meta-2625-r209-fourth-or-packing. No desk submission, lease renewal or release was applicable.
