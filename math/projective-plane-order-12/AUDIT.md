# Audit: projective plane of order 12

What each claim rests on, and which checks have been done. ✅ done, ❌ not done.

| Claim | Proof type | Checks | Not done |
|---|---|---|---|
| Lemma 2 (fixed points mod p) | Classical, by hand | ✅ Lean, via Mathlib's `Equiv.Perm.card_compl_support_modEq` | — |
| Lemma 3 (basic facts on fixed points and blocks) | By hand | ✅ Lean (`TD.card_through`, `card_fixedGroups_modEq`, `card_fixedIn_modEq`, `card_fixedThrough_modEq`) | — |
| Lemma 4 (a moved point, all groups fixed) | By hand | ✅ Lean (`IsAut.sum_fixedIn_le`) | — |
| Lemma 5 (a moved group) | By hand | ✅ Lean (`IsAut.card_fixedBlocks_le`, `IsAut.sum_fixedThrough_le`) | — |
| Lemma 6 (fixed blocks = f_i f_j) | By hand | ✅ Lean (`IsAut.card_fixedBlocks_eq`) | — |
| Theorem 1 | By hand | ✅ Lean (`prime_order`, `order_five`, `order_five_fixedBlocks`, `order_eleven`, `order_eleven_fixedBlocks`), no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound` | ❌ refereeing |
| Proposition 7 (order 11 structure) | By hand | ✅ written out in full in the paper | ❌ Lean |
| Proposition 8 (order 5 structure) | By hand | ✅ written out in full in the paper | ❌ Lean |
| Orders 2, 3, 5, 11 themselves | Open | — | — |

Notes on the formalization:

- The design and its automorphisms are defined from scratch (`TDAut.TD`, `TDAut.IsAut`), so a reader should check that these definitions say what the paper says. A block is a set of points meeting each group in exactly one point, two points in different groups lie in exactly one block, and an automorphism is a permutation preserving groups and blocks. "Order p" is expressed as `g ^ p = 1` and `g ≠ 1` with `p` prime.
- Checked with Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, the versions pinned by formal-conjectures commit `9097e2f90e66`.

The results have not been refereed. Theorem 1 does not appear in the literature we consulted, but it is elementary and may be known to specialists.
