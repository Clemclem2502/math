# Audit: projective plane of order 12

What each claim rests on, and which checks have been done. ✅ done, ❌ not done.

| Claim | Proof type | Checks | Not done |
|---|---|---|---|
| Lemma 3 (fixed points mod p) | Classical, by hand | ✅ Lean, via Mathlib's `Equiv.Perm.card_compl_support_modEq` | — |
| Lemma 4 (basic facts on fixed points and blocks) | By hand | ✅ Lean (`TD.card_through`, `card_fixedGroups_modEq`, `card_fixedIn_modEq`, `card_fixedThrough_modEq`) | — |
| Lemma 5 (a moved point, all groups fixed) | By hand | ✅ Lean (`IsAut.sum_fixedIn_le`) | — |
| Lemma 6 (a moved group) | By hand | ✅ Lean (`IsAut.card_fixedBlocks_le`, `IsAut.sum_fixedThrough_le`) | — |
| Lemma 7 (fixed blocks = f_i f_j) | By hand | ✅ Lean (`IsAut.card_fixedBlocks_eq`) | — |
| Theorem 1 | By hand | ✅ Lean (`prime_order`, `order_five`, `order_five_fixedBlocks`, `order_eleven`, `order_eleven_fixedBlocks`), no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound` | ❌ refereeing |
| Lemma 8 (permutations with f^(p²) = 1 on fewer than p² points) | Classical, by hand | ✅ Lean (`iterate_prime_of_sq`) | — |
| Lemma 9 (no automorphism of order 25 or 121) | By hand | ✅ Lean (`IsAut.pow_five_eq_one`, `pow_eleven_eq_one`) | — |
| Lemmas 10, 11 (commuting automorphisms of order 5 or 11) | By hand | ✅ Lean (`commute_order_five`, `commute_order_eleven`) | — |
| Lemma 12 (centralizer of an automorphism of order 11) | By hand | ✅ Lean (`eq_one_of_commute_order_eleven`) | — |
| Theorem 2 | By hand, with Cauchy and Sylow | ✅ Lean (`prime_dvd_card_autGroup`, `not_dvd_card_autGroup_25`, `not_dvd_card_autGroup_121`, `orderOf_ne_33`, `orderOf_ne_55`), no `sorry`, standard axioms only | ❌ refereeing |
| Proposition 13 (order 11 structure) | By hand | ✅ written out in full in the paper | ❌ Lean |
| Proposition 14 (order 5 structure) | By hand | ✅ written out in full in the paper | ❌ Lean |
| Orders 2, 3, 5, 11 themselves | Open | — | — |

Notes on the formalization:

- The design and its automorphisms are defined from scratch (`TDAut.TD`, `TDAut.IsAut`, `TDAut.autGroup`), so a reader should check that these definitions say what the paper says. A block is a set of points meeting each group in exactly one point, two points in different groups lie in exactly one block, and an automorphism is a permutation preserving groups and blocks. "Order p" is expressed as `g ^ p = 1` and `g ≠ 1` with `p` prime.
- "|Γ| = 2^a 3^b 5^c 11^d with c, d ≤ 1" is formalized as three statements: every prime divisor of `Nat.card (autGroup D)` is 2, 3, 5 or 11, and neither 25 nor 121 divides it.
- Checked with Lean 4.33.1 and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474`, the versions pinned by formal-conjectures commit `9097e2f90e66`.

The results have not been refereed. Theorems 1 and 2 do not appear in the literature we consulted, but they are elementary and may be known to specialists.
