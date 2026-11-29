# Theorems

Every result in this repository, with its exact statement, how it is proved, and where. Status labels: **proved by hand and formally verified** (Lean 4 + Mathlib), **proved by hand** (not formalized), **open**. No result here depends on a computer search.

## Projective plane of order 12

Notation. A TD(k,n) is a transversal design: kn points in k groups of size n, and blocks meeting every group once, such that two points in different groups lie in exactly one block. It is equivalent to k − 2 MOLS of order n. Six MOLS of order 12 are a TD(8,12), and a projective plane of order 12 gives a TD(13,12). An automorphism is a permutation of the points that maps blocks to blocks and groups to groups. Write σ = (0 1 2 3 4)(5 6 7 8 9), fixing 10 and 11.

### Theorem 1 (proved by hand and formally verified)

Let g be an automorphism of prime order p of a TD(8,12). Then p ∈ {2, 3, 5, 11}. Moreover:

1. if p = 5, then g fixes exactly three groups, exactly two points in each of them, and exactly four blocks;
2. if p = 11, then g fixes every group, exactly one point in each group, and exactly one block.

- Proof: count fixed groups, fixed points and fixed blocks modulo p, then bound them with two incidence counts (Lemmas 5 and 6 of the paper: one through a moved point, one through a moved group) and Lemma 7 (fixed blocks = f_i · f_j for two fixed groups). Paper §2–3.
- Lean: [`lean/TD812.lean`](math/projective-plane-order-12/lean/TD812.lean), theorems `TDAut.prime_order`, `TDAut.order_five`, `TDAut.order_five_fixedBlocks`, `TDAut.order_eleven`, `TDAut.order_eleven_fixedBlocks`. No `sorry`; axioms `propext`, `Classical.choice`, `Quot.sound` only.

### Theorem 2 (proved by hand and formally verified)

Let Γ be the automorphism group of a TD(8,12). Then |Γ| = 2^a · 3^b · 5^c · 11^d with c, d ∈ {0, 1}. An automorphism of order 11 commutes with no automorphism of order 3 or 5; in particular no automorphism has order 33 or 55.

- Proof: Cauchy's theorem and Theorem 1 give the primes. No element has order 25 (its 5th power would fix all 8 groups) or 121 (there are only 96 points). Two commuting automorphisms of order 5, or of order 11, generate a cyclic group (Lemmas 10 and 11, using Theorem 1 to count fixed groups and fixed points of g⁻ᵐh). A subgroup of order 25 or 121 given by Sylow's theorem is abelian, hence would be cyclic, which is excluded. For the centralizer statement, the points fixed by k in a k-fixed group form an h-invariant set with exactly one h-fixed point, so there are 1 or 12 of them, which Theorem 1 rules out (Lemma 12). Paper §4.
- Lean: [`lean/AutGroup.lean`](math/projective-plane-order-12/lean/AutGroup.lean), theorems `TDAut.prime_dvd_card_autGroup`, `TDAut.not_dvd_card_autGroup_25`, `TDAut.not_dvd_card_autGroup_121`, `TDAut.eq_one_of_commute_order_eleven`, `TDAut.orderOf_ne_33`, `TDAut.orderOf_ne_55`. The automorphism group is `TDAut.autGroup D`, a subgroup of the permutations of the 96 points.

### Proposition 13 (proved by hand)

Let g be an automorphism of order 11 of a TD(8,12), and label each group Z₁₁ ∪ {∞} so that g acts as x ↦ x + 1. The blocks are the all-∞ block and the orbits of 13 base blocks: five with all coordinates finite, and one with ∞ exactly in coordinate i for each i. For every pair of coordinates i ≠ j, the 11 base blocks finite in both have pairwise distinct differences x_j − x_i (condition (D)). Conversely, every such array gives a TD(8,12) with an automorphism of order 11.

- Proof: paper §5.1.

### Proposition 14 (proved by hand)

A TD(8,12) with an automorphism of order 5 exists if and only if there are Latin squares L and S of order 12 with L(σu, σv) = σL(u,v) for all u, v, and S orthogonal to L, to S^σ and to S^σ², where S^σ(u,v) = S(σ⁻¹u, σ⁻¹v).

- Proof: paper §5.2.

### Open

- Order 11: can condition (D) of Proposition 13 be satisfied?
- Order 5: do the squares L and S of Proposition 14 exist?
- Orders 2 and 3.
- The existence of six MOLS of order 12, and of a projective plane of order 12.
