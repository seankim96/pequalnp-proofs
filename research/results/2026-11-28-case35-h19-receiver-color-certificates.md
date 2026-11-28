# L-meta-2625 · case 35 · OR(10,12) and residual receiver colors

The parent is `cb319dee579be3ca988bceef66bc7deb4be0998e`. The public desk snapshot at 13:27:26 UTC on 2026-11-28 classified L-meta-2625 as a conjecture. A targeted standard desk request returned no lease. No upstream submission or lease action was taken.

## Restricted circuit exclusion

Use the same 52 positive and 468 negative rows as the parent. Fix 17 physical gates in case 35, total size 63, exactly 19 physical reads of guard wire 32, and ten ordinary ANDs plus nineteen ORs in the suffix. Fix the first three ordinary gates to AND(3,15), OR(12,42), OR(10,12). The fourth and fifth are arbitrary ORs, including shared guard masks and dependencies. Test AND in the sixth position.

The parent frontier had 772 independent and 151 dependent products, union 859, with 323 signed-maximal representatives. Grouping in batches of four and recursively splitting failed groups gave 199 independently replayed integer certificates. Their OR floors are 20 (126 records) and 21 (73). Six dependent products survived, with five maximal representatives. The weighted pass provided five more floor-20 certificates. Refiltering leaves both sets empty. Re-enumerating 3,703,281 independent and 344,143 dependent OR operand pairs gave the identical empty frontier.

The grouped pass used four workers, greedy witness cliques and exact packing without a per-packing time cap. The weighted pass used single-thread HiGHS with 12 seconds per objective. Only explicit certificates passing the integer checker were counted. A separate direct CaDiCaL run with the same physical prefix and a lower limit of 19 guard reads reached its 90-second deadline, with 56 encoded rows and zero decoded candidates. Its verdict was UNKNOWN.

At this stage 44/78 raw pairs and 1,252/2,585 third columns are covered. OR(1,9) is the smallest remaining frontier, with 857 independent and 311 dependent products, union 1,109, of which 515 are maximal. A fresh enumeration byte-matched the archived frontier (SHA-256 `26fc66bdad88f96b47be62b6b0e70568cb3100e89ad5d64a190c709e449a26a9`). The 2,736-rank archive has decompressed digest `c76e30ac211631c486250b98b9a234e1f73ed42ac8b21d8076855ef85f2c4e6b`.

## Residual graphs after OR(3,12)

Reused the 766 canonical unmasked independent operand layouts from the parent. Of these, 24 had undetermined minimum bit width. After folding dominated vertices, we enumerated maximal independent sets of the residual graph using Bron–Kerbosch on its complement. A 15-second HiGHS LP per layout maximized total nonnegative vertex weight with capacity one on each independent set. Search returned a clique on 132 or 133 rows for every one of the 24 unresolved layouts. Each clique was checked edge by edge on the original 468-row graph. A valid clique and an explicit coloring suffice here even if a different algorithm previously timed out.

For all 766 layouts the minimum number of free Boolean receiver bits is now known: 514 need seven, 252 need eight. The exact chromatic number is certified on 436 layouts, up from 304 in the parent. The width only allows arbitrary Boolean receiver columns. It does not establish the number of OR gates to synthesize those columns. Neither the coloring calculation nor the fixed-prefix exclusion settles the unrestricted circuit question.

The incremental ledger stores 255 strengthened cliques, 123 improved colorings and 14 weighted lower certificates over 320 layouts (categories overlap). Replay constructs the adjacency matrix by two independent methods, checks the complete layout set, every clique edge and every color class on the original graph. For a weighted certificate it enumerates maximal independent sets on the positive-weight support and verifies the capacity with integer arithmetic. Replay requires no LP solver calls.

```sh
export OPENBLAS_NUM_THREADS=1 OMP_NUM_THREADS=1
r=research/results
python research/order3_case35_h19_extend_census.py "$r/case35-h19-verified-ranks-51.json.gz" 6b0b074360e33f0d83f98fdea5ac3fe51fd33a5f768fcc0db4fab459371d07f7 52 --pair 10 12 --fresh --write-to /tmp
python research/order3_case35_receiver_fractional_colors.py verify "$r/case35-h19-3-12-color-delta-52.json.gz"
```
