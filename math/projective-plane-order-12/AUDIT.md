# Audit: projective plane of order 12

What each claim rests on, and which checks have been done. ✅ done, ❌ not done.

| Claim | Proof type | Independent checks | Not done |
|---|---|---|---|
| Lemma 2 (sub-design bound) | Classical, by hand | ✅ standard result | — |
| Lemma 3, Corollary 4 | By hand | ✅ elementary, written out in full in the paper | ❌ Lean |
| Proposition 5 (Z₁₁ base-block structure) | By hand | ✅ the 2-MOLS example expands to a valid orthogonal array (`verify.py`) | ❌ Lean |
| Lemma 6 (normalization of the base blocks) | By hand | ✅ proof in the paper; ✅ tested on the Z₇ instances and on Z₁₁ with k = 4 (see the paper's status section) | ❌ Lean |
| Theorem 1, t ≥ 3 impossible | Computer-assisted | ✅ two independent encodings agree on every case from k = 5 to 8; ✅ two k = 8 cases also solved with Glucose; ✅ every run logged | ❌ DRAT/LRAT certificates (building the checkers was blocked in the cloud environment); ❌ Lean |
| Theorem 1, t = 2 exists | Explicit example | ✅ `example_two_mols_base_blocks.txt` checked by `verify.py` | — |
| Proposition 7 (no order 7) | By hand | ✅ short counting proof in the paper | ❌ Lean |
| Proposition 8 (order-5 reduction) | By hand | ✅ proof written out in the paper; ✅ the SAT encoding of the resulting problem accepts a known solution from the affine plane of order 11 and rejects invalid controls | ❌ Lean |
| Order 5 itself | Open | — | — |

The results have not been refereed. Theorem 1 and Proposition 7 do not appear in the literature we consulted, but they may be known to specialists.
