# Theorems

Every result in this repository, with its exact statement, how it is proved, and where the proof lives. Status labels: **proved by hand**, **computer-assisted** (proved, relying on a computation that is published and logged but not formally certified), **open**.

## Projective plane of order 12

Notation. A TD(k,n) is a transversal design, equivalent to k − 2 MOLS of order n. A projective plane of order 12 is a TD(13,12) with extra structure, and six MOLS of order 12 are a TD(8,12). Write σ = (0 1 2 3 4)(5 6 7 8 9), fixing 10 and 11.

### Theorem 1 (computer-assisted)

A set of t mutually orthogonal Latin squares of order 12 whose transversal design TD(t+2,12) admits an automorphism of order 11 exists if and only if t ≤ 2. In particular no five or six MOLS of order 12 admit such an automorphism.

- Proof: reduction to a quasi-difference structure over Z₁₁ (Proposition 5, Lemma 6), then 164 SAT runs with two independent encodings, all unsatisfiable for t ≥ 3. An explicit example shows t = 2.
- Where: [paper](math/projective-plane-order-12/paper/main.pdf) §3–4, [code/order11](math/projective-plane-order-12/code/order11), [logs/order11](math/projective-plane-order-12/logs/order11).

### Corollary 4 (proved by hand)

Let g be an automorphism of prime order p of a TD(k,12), k ≥ 3. (1) If p = 11 and k ≤ 10, then g fixes every group and exactly one point in each. (2) If k = 8 and g fixes every group, then p ∈ {2, 3, 11}. (3) If k = 8, then p ∈ {2, 3, 5, 7, 11}, and if p ∈ {5, 7} then g moves some group.

- Proof: fixed-point counting and the sub-design bound n ≥ (k − 1)m (Lemmas 2 and 3). Paper §2.

### Proposition 7 (proved by hand)

No TD(8,12) admits an automorphism of order 7.

- Proof: such an automorphism permutes seven groups cyclically and fixes at least 25 blocks, while at most 12 blocks can be fixed. Paper §5.

### Proposition 8 (proved by hand)

An automorphism of order 5 of a TD(8,12) permutes five groups cyclically and fixes three, acting on each fixed group as σ. The design is then equivalent to a Latin square L of order 12 with L(σu, σv) = σL(u,v), together with a Latin square S such that L, S, S^σ, …, S^σ⁴ are mutually orthogonal, where S^σⁱ(u,v) = S(σ⁻ⁱu, σ⁻ⁱv).

- Proof: paper §5.

### Consequence

Every automorphism of prime order of six MOLS of order 12 has order 2, 3 or 5 (Corollary 4, Theorem 1, Proposition 7).

### Open

- Order 5: does the configuration of Proposition 8 exist? Search in progress.
- Orders 2 and 3.
- The existence of a projective plane of order 12 itself.
