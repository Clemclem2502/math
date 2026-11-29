# Research journey

A log of what was tried, in order, including what did not work. Dates are 2026.

## 28 November: setup and Erdős Problem 101

- Set up Lean 4 with Mathlib and [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (commit `9097e2f90e66`) to work on problems from Left to Solve.
- First target: Erdős Problem 101 (the number of lines containing exactly four points, with no five collinear, is o(n²)). This is a genuine open problem. Only the trivial O(n²) bound was proved in Lean. That is not progress on the problem, so the folder was removed on 29 November.

## 28–29 November: projective plane of order 12, first attempts

Target: `erdos_723.variants.eq_12`, existence of a projective plane of order 12, treated as an open research problem. A full answer is not expected, so the work looks for weaker results that are new.

1. **Literature.** For planes, every collineation group is cyclic of order 1, 2 or 3 (Janko and van Trung 1981–82, Akiyama, Suetake and Tanaka 2019 and 2023). For MOLS, N(12) ≥ 5 and group-based constructions stop at 5 (Evans 2013). Nothing seemed known about symmetries of six MOLS of order 12, which is the weaker structure studied here.
2. **Order 11, by computer.** A symmetry of order 11 gives a quasi-difference structure over Z₁₁. A SAT search with two encodings found no such structure for three or more MOLS. This was a computer search, not a proof a reader can check, so it was **withdrawn** on 29 November (it is still in the git history, commit 656c048 and earlier). The structural reduction behind it is kept as Proposition 13, which is proved by hand.
3. **Order 7.** Fixed-block counting rules it out by hand. This is now part of Theorem 1.
4. **Order 5, by computer.** Direct SAT encodings, cube-and-conquer, an orbit-matrix formulation, a backtracking search, and finally an enumeration of invariant squares up to symmetry were tried. None finished, and the approach was **stopped** on 29 November in favour of proofs. The structural reduction is kept as Proposition 14, proved by hand.

## 29 November: proofs only, then Lean

Rule adopted: results must be proved, not computed, and then formalized.

1. **Theorem 1.** Counting fixed groups, fixed points and fixed blocks modulo p, together with two incidence bounds (through a moved point, and through a moved group), shows that an automorphism of prime order of a TD(8,12) has order 2, 3, 5 or 11. For order 5 it fixes exactly 3 groups, 2 points in each and 4 blocks; for order 11 it fixes every group, 1 point in each and 1 block. This subsumes the earlier hand results for orders 7 and 13 and up.
2. **Lean.** Transversal designs and their automorphisms were defined from scratch on top of Mathlib, and all of Theorem 1 was formalized (`math/projective-plane-order-12/lean/TD812.lean`). It builds with no `sorry` and only the standard axioms. The mod-p count comes from Mathlib's `Equiv.Perm.card_compl_support_modEq`.
3. **Paper.** Rewritten around the hand proofs: Theorem 1 with full proof, then the reductions for orders 11 and 5, and a section on the formalization.
4. **Orders 11 and 5, by hand.** Tried power sums and character sums over Z₁₁ for condition (D): the second moments only give back the design axioms, and nothing contradictory appeared. No hand proof is in reach for now.
5. **Theorem 2 (the full automorphism group).** Theorem 1 pins down the fixed structure for orders 5 and 11 so tightly that commuting symmetries can be controlled: two commuting symmetries of order 5 (or of order 11) generate a cyclic group, a symmetry of order 11 commutes with none of order 3 or 5, and nothing has order 25 or 121. With Sylow's theorem, the symmetry group has order 2^a 3^b 5^c 11^d with c, d ≤ 1 and no element of order 33 or 55. Formalized in `lean/AutGroup.lean`, using Mathlib's Cauchy and Sylow theorems.

## Not done

- Propositions 13 and 14 are not formalized.
- The cases of order 2, 3, 5 and 11 are open.
