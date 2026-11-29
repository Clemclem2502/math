# MOLS of order 12 with an automorphism of order 11

Part of the investigation of the projective plane of order 12 (Erdős Problem 723, `eq_12`), which is still open. This folder settles a weaker side question.

**Result (computer-assisted).** A set of t mutually orthogonal Latin squares of order 12 whose transversal design has an automorphism of order 11 exists if and only if t ≤ 2. In particular, no 5 or 6 MOLS of order 12 have such a symmetry.

- `mols-12-order-11.pdf`: the paper (Typst source in `paper.typ`)
- `code/encoding_a.py`, `code/encoding_b_cadical.py`, `code/encoding_b_glucose.py`: the two independent SAT encodings (need `pip install python-sat`)
- `code/cases_k*.txt`: the symmetry classes (one run per line)
- `code/verify.py`: expands base blocks into a full orthogonal array and checks it
- `code/example_two_mols_base_blocks.txt`: two MOLS of order 12 with an automorphism of order 11
- `logs/all_runs.txt`: output of all 164 solver runs (all UNSAT)

Also in the paper, proved by hand: no 6 MOLS of order 12 have a symmetry of order 7, so every symmetry of prime order of 6 MOLS(12) has order 2, 3 or 5. The order-5 case is reduced to one Latin square orthogonal to two shifted copies of itself (`code/order5_search.py`), which is still unresolved.

Not formally verified. There is no Lean proof, and no DRAT or LRAT certificates were checked.

Reproduce one case: `python3 code/encoding_a.py 11 5 1,2,3,4,5,6,7`
