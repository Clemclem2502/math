# Projective plane of order 12

**Status: OPEN.** Partial results below.

**Problem.** Does a projective plane of order 12 exist? This is the `eq_12` variant of Erdős Problem 723 in [formal-conjectures](https://github.com/google-deepmind/formal-conjectures):

```lean
theorem erdos_723.variants.eq_12 : ∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L)
    (pp : ProjectivePlane P L), pp.order = 12
```

A plane of order 12 is the same as 11 mutually orthogonal Latin squares (MOLS) of order 12, or a transversal design TD(13,12). Only 5 MOLS of order 12 are known. For planes, every collineation group is known to be cyclic of order 1, 2 or 3 (Janko and van Trung, then Akiyama, Suetake and Tanaka). The results here are about the weaker structure of 6 MOLS, a TD(8,12), which need not extend to a plane.

## Results

| Result | Statement | Proof | Where |
|---|---|---|---|
| Theorem 1 | A set of t MOLS of order 12 whose transversal design has an automorphism of order 11 exists if and only if t ≤ 2 | Computer-assisted: Z₁₁ quasi-difference reduction, 164 SAT runs, two independent encodings | Paper §3–4, `code/order11/`, `logs/order11/` |
| Corollary 4 | An automorphism of prime order of a TD(8,12) fixing every group has order 2, 3 or 11 | By hand (sub-design counting) | Paper §2 |
| Proposition 7 | No TD(8,12) has an automorphism of order 7 | By hand (fixed blocks) | Paper §5 |
| Proposition 8 | An automorphism of order 5 of a TD(8,12) is equivalent to a Latin square L with L(σu,σv) = σL(u,v) and a square S with L, S, S^σ, …, S^σ⁴ mutually orthogonal, σ of type 5²1² | By hand | Paper §5 |

So every automorphism of prime order of 6 MOLS of order 12 has order 2, 3 or 5.

## Open

- **Order 5.** Decide the problem of Proposition 8. Plain SAT runs gave no answer within hours. An exhaustive search over the invariant squares L up to symmetry is in progress (`code/order5/`).
- **Orders 2 and 3.** Not attacked yet.

## Files

| Path | Content |
|---|---|
| `paper/main.pdf`, `paper/main.typ` | The paper and its Typst source |
| [AUDIT.md](AUDIT.md) | What has been checked, and what has not |
| `code/order11/encoding_a.py`, `encoding_b_cadical.py`, `encoding_b_glucose.py` | The two independent SAT encodings for order 11 (need `pip install python-sat`) |
| `code/order11/cases_k*.txt` | The symmetry classes, one solver run per line |
| `code/order11/verify.py` | Expands base blocks into a full orthogonal array and checks it |
| `code/order11/example_two_mols_base_blocks.txt` | Two MOLS of order 12 with an automorphism of order 11 |
| `code/order5/sat_search.py` | SAT formulation of the order-5 problem (unresolved) |
| `logs/order11/all_runs.txt` | Output of all 164 order-11 solver runs (all UNSAT) |

Reproduce one order-11 case: `python3 code/order11/encoding_a.py 11 5 1,2,3,4,5,6,7`
