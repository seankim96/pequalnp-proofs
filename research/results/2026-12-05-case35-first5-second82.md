# L-meta-2625 · Case 35, OR ranks (5,82,2700)

Resumed fork commit `4ba17871a878a5fc20463c0262d9740ba9beb90a`. The project map dated 2026-12-04 21:22 UTC lists the unrestricted 63-gate claim as a conjecture. The targeted standard desk call returned no assignment or lease. Both author PRs #7762 and #8170 were merged with no review requests, and the account had no open upstream PR. The [checked one-file contribution](https://github.com/seankim96/pequalnp-proofs/commit/a3c0e1a6dba253e8a4159d0116f203c6d044f056) is on the fork.

## What was decided

At the fixed 17-gate Case 35 prefix, the first two ORs are (30,36) and (0,12). The allocation has 19 total guard reads, with 20 ORs, 17 guard-reading ANDs and nine ordinary ANDs in the suffix. The first two OR operands may use guard masks. After these choices all nonempty conjunctions and fan-out are free in the relaxation. Local ranks order distinct truth columns on 52 positive and 468 negative tests.

Independent raw-row replay checked all 4,368 third candidates after second rank 82. Exactly one remained, rank 2700, whose column equals OR(13,42). All 4,447 fourth candidates at that node failed the cover bounds. Thus the entire second-rank-82 branch is computationally excluded. The previous run counted its third candidates. This run replayed those and enumerated the fourth candidates.

On the projection to all 52 positives and negative row 46, the optimum residual OR cost is **18 before** adding OR(13,42) and **17 after**. The theorem quantifies over binary monotone circuits, with unbounded AND gates in each lower bound. The upper witnesses have only 18 and 17 gates in total respectively. The extra input is explicitly defined as the OR of bits 13 and 42 in the statement. Its construction costs one OR. Thus both projected optima use the same total OR budget after charging for the extra input. A 19-row packing before and an 18-row packing after prove the lower bounds. This single-pivot result does not certify the 520-row exclusion.

Repository checker on Lean 4.36.0: `ACCEPTED (check): PEqualNP.Research.PlaneCase35Grant2700Saving; axioms [propext, Quot.sound, Classical.choice]; kernel re-checked 2306 constants`. The manifest digests were compared with the candidate and upstream base `11f17caa16e9dfef11967eae16aeda21ac799150`. Seven regression tests passed. An earlier verifier process exited 137 without a verdict while an optional parallel replay was also interrupted. The raw rank-82 replay had already completed separately.

## Resume point

Counts below are (attempted nodes, enumerated candidates, surviving candidate edges, timeouts). Fourth OR: [72, 319904, 0, 0]. Fifth OR: [0, 0, 0, 0]. Jobs used 120 wall seconds per fourth-OR node and 150 per fifth-OR node, if any. Timeouts leave their original paths open as UNKNOWN. Raw rank-82 replay was capped at 200 seconds and completed.

Input frontier: 216 second roots and 2,135 pending paths. After new continuations and signed transfers: **164 roots and 2041 paths**. Resume with `case35-first5-final-207.json`; first pending path below rank 5 is `[209, 2773]`. The pass files include parent and ordered-choice hashes. To rebuild a frontier, run `research/order3_case35_continuation_frontier.py` with the parent followed by the stage files listed in its input_sha256 object, in order.

```sh
python research/order3_case35_first5_rank82_replay.py
PYTHONPATH=research python -m unittest discover -s research -p 'test_order3_case35*.py'
node tools/check-lean.mjs lean/PEqualNP/Research/PlaneCase35Grant2700Saving.lean research/statements/PlaneCase35Grant2700Saving.txt check
```
