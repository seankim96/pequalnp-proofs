# L-meta-2625 · checkpoint 105 · guarded wire 31

Case 35, third OR (19,31,1), wire 31 OR (wire 19 AND guard wire 32). With exactly 19 guard-reading ANDs, ten ordinary ANDs and at most 19 suffix ORs, integer certificate replay excludes all 41 candidates (30 maximal). All eleven grouped certificates give a floor of 20. All eleven are necessary within this ledger. The weighted stage received zero products. Source frontier SHA-256 (uncompressed) is 92a043cc6d8c538ca0e2d78d73ed6ba42064ad853ceae5d69d9a88645a17ade7.

Direct CaDiCaL search at the broader budget of at least 19 guard reads, with all positives, negative seeds 8,103,243,404,421 and a 180-second limit, ended UNKNOWN, 59 encoded rows and zero decoded candidates. Exact physical prefix:
python research/order3_prefix_search.py --case 35 --third AND 15 27 --fourth AND 17 26 --fifth AND 13 26 --sixth AND 13 27 --seventh OR 2 6 --eighth AND 1 24 --ninth AND 15 32 --tenth AND 25 32 --eleventh AND 0 17 --twelfth AND 0 23 --thirteenth AND 0 25 --fourteenth OR 17 19 --fifteenth OR 20 24 --after-fifteen OR 39 40 --after-fifteen AND 7 41 --after-fifteen AND 3 15 --after-fifteen OR 12 42 --after-fifteen AND 19 32 --after-fifteen OR 31 45 --all-positives --negative-seed 8 --negative-seed 103 --negative-seed 243 --negative-seed 404 --negative-seed 421 --operator-bounds --shared-guard-budget --min-guard-reads 19 --seconds 180 --solver "$CADICAL"

## Resume

The complete census covers 1,574 of 2,585 distinct third columns. Resume with (19,33,1): 24 independent and one dependent product, 25 distinct and 22 maximal. Its uncompressed SHA-256 is cb22f6399cc50c60a87a91a8f42adabe6f8b1d56cfc32cc9cc2e48ada2a6fb45. The updated archive contains 10,575 rank records, uncompressed SHA-256 aa335352ef3ebc922cc82e3a2edd88d149c2f3fc67db42e5eca2e15627baea5a.

The general bounded-separation theorem received ACCEPTED (check) from the pinned Lean 4.36.0 project checker at upstream base d89d32263e0c114e19eb1fa2703894ea1d3c8feb. The verifier kernel rechecked 2,147 constants and all 95 manifest source hashes matched. The single-file fork commit is 5350d62bf46b3d6a69eb0d366d59cd577402a145.
