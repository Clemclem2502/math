# Projective plane of order 12

**Status: OPEN.** Partial results below, proved by hand and formally verified in Lean 4.

**Problem.** Does a projective plane of order 12 exist? This is the `eq_12` variant of Erdős Problem 723 in [formal-conjectures](https://github.com/google-deepmind/formal-conjectures):

```lean
theorem erdos_723.variants.eq_12 : ∃ (P L : Type) (_ : Membership P L) (_ : Fintype P) (_ : Fintype L)
    (pp : ProjectivePlane P L), pp.order = 12
```

A plane of order 12 is the same as 11 mutually orthogonal Latin squares (MOLS) of order 12. Only 5 MOLS of order 12 are known. For planes, every collineation group is known to be cyclic of order 1, 2 or 3 (Janko and van Trung, then Akiyama, Suetake and Tanaka). The results here are about the weaker structure of 6 MOLS, a transversal design TD(8,12), which need not extend to a plane and whose existence is also open.

## Results

| Result | Statement | Proof | Lean |
|---|---|---|---|
| Theorem 1 | An automorphism of prime order p of a TD(8,12) has p ∈ {2, 3, 5, 11} | By hand | ✅ `prime_order` |
| Theorem 1(1) | p = 5: exactly 3 fixed groups, 2 fixed points in each, 4 fixed blocks | By hand | ✅ `order_five`, `order_five_fixedBlocks` |
| Theorem 1(2) | p = 11: every group fixed, 1 fixed point in each, 1 fixed block | By hand | ✅ `order_eleven`, `order_eleven_fixedBlocks` |
| Proposition 7 | p = 11 is equivalent to a quasi-difference structure over Z₁₁ | By hand | not formalized |
| Proposition 8 | p = 5 is equivalent to Latin squares L, S with L(σu,σv) = σL(u,v) and S orthogonal to L, S^σ, S^σ² | By hand | not formalized |

## Open

- **Order 11.** Can condition (D) of Proposition 7 be satisfied?
- **Order 5.** Do the squares L and S of Proposition 8 exist?
- **Orders 2 and 3.** The congruences give much less here.

## Files

| Path | Content |
|---|---|
| `paper/main.pdf`, `paper/main.typ` | The paper and its Typst source |
| `lean/TD812.lean` | Lean 4 formalization of Theorem 1 (definitions of transversal designs and automorphisms from scratch, on top of Mathlib) |
| `lean/lakefile.toml`, `lean/lake-manifest.json`, `lean/lean-toolchain` | Lake project pinned to Lean 4.33.1 and Mathlib `0df444a` |
| [AUDIT.md](AUDIT.md) | What has been checked, and what has not |

Check the Lean proof: `cd lean && lake exe cache get && lake build`.
