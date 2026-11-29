# Research journey

A log of what was tried, in order, including what did not work. Dates are 2026.

## 28 November: setup and Erdős Problem 101

- Set up Lean 4 with Mathlib and [formal-conjectures](https://github.com/google-deepmind/formal-conjectures) (commit `9097e2f90e66`) to work on problems from Left to Solve.
- First target: Erdős Problem 101 (the number of lines containing exactly four points, with no five collinear, is o(n²)). This is a genuine open problem. Only the trivial O(n²) bound was proved in Lean. That is not progress on the problem, so the folder was removed on 29 November.

## 28–29 November: projective plane of order 12

Target: `erdos_723.variants.eq_12`, existence of a projective plane of order 12, treated as an open research problem. A full answer is not expected, so the work looks for weaker results that are new.

1. **Literature.** For planes, every collineation group is cyclic of order 1, 2 or 3 (Janko and van Trung 1981–82, Akiyama, Suetake and Tanaka 2019 and 2023). For MOLS, N(12) ≥ 5 and group-based constructions stop at 5 (Evans 2013). Nothing seemed known about symmetries of six MOLS of order 12, which is the weaker structure studied here.
2. **Order 11.** Since 12 = 11 + 1, a symmetry of order 11 gives a quasi-difference structure over Z₁₁. After normalization the problem splits into a few dozen classes. Every class with three or more MOLS is unsatisfiable, with two independent SAT encodings (164 runs). Two MOLS with this symmetry exist. Result: **Theorem 1**.
3. **Order 7.** Fixed-block counting rules it out by hand: **Proposition 7**.
4. **Order 5.** The counting is consistent, so only a structural reduction comes by hand: **Proposition 8**.
5. **Order 5, attempts that failed.**
   - Direct SAT encodings (with and without the sixth square L, with orbit-representative variables, with cube-and-conquer on 246 cubes) ran for over two hours on four cores with no answer.
   - The same solvers could not even find a known solution of the analogous problem of order 11 within five minutes, which suggests SAT is the wrong tool here.
   - A tactical-decomposition (orbit matrix) formulation was also too slow for SAT.
   - A dedicated backtracking search over the cells, with propagation of all orthogonality constraints, has an estimated search tree of about 10²⁰ nodes.
6. **Order 5, current approach.** Enumerate the invariant squares L up to a symmetry group of order 2.4 × 10⁷ (an estimated 2.9 million classes), using canonical forms. For each L, the classes of S through the four cells fixed by σ must be four pairwise compatible transversals of a special shape. This is rare, and the few squares that pass get a full exact-cover check. The search is running. The canonical forms passed an invariance test on 1,500 random symmetries, and the transversal stage agrees with an independent SAT encoding on every sample tested so far.

## Not done

- No DRAT or LRAT certificates for the SAT results: building the proof checkers was blocked in the cloud environment.
- No Lean formalization of any result.
