# math

Proofs of math problems, one folder per problem under `math/`. Each folder holds:

- a readable PDF write-up, plus its Typst source
- a Lean 4 file checked with Mathlib on top of [formal-conjectures](https://github.com/google-deepmind/formal-conjectures), or the code and logs when the proof is computer-assisted

| Problem | Status |
|---|---|
| [MOLS of order 12 with a symmetry of order 11](math/mols-12-order-11) | Computer-assisted: at most 2 MOLS of order 12 share an automorphism of order 11. Side result on the open order-12 plane problem. |
| [Erdős 101](math/erdos-101) | Open problem. Proved here: the easy O(n²) bound (at most n²/12 four-point lines). |

## Checking a Lean file

Clone formal-conjectures at commit `9097e2f90e66`, run `lake exe cache get`, copy the file into the checkout and run `lake env lean <file>`.
