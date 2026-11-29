import Mathlib

/-!
# Automorphisms of prime order of a transversal design TD(8, 12)

A transversal design `TD(k, n)` has `k * n` points split into `k` groups of size `n`, and a
family of blocks such that every block meets every group in exactly one point and any two
points from different groups lie in exactly one block. A `TD(8, 12)` is the same thing as six
mutually orthogonal Latin squares of order 12; whether one exists is open.

Main results, for an automorphism `g` of a `TD(8, 12)` with `g ^ p = 1`, `g ≠ 1`, `p` prime:

* `TDAut.prime_order`: `p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 11`.
* `TDAut.order_five`: if `p = 5`, then `g` fixes exactly 3 groups and exactly 2 points in
  each of them; `TDAut.order_five_fixedBlocks`: it fixes exactly 4 blocks.
* `TDAut.order_eleven`: if `p = 11`, then `g` fixes every group and exactly 1 point in each;
  `TDAut.order_eleven_fixedBlocks`: it fixes exactly 1 block.

The proofs are by counting fixed points modulo `p`; no computation is involved.
-/

open Finset

namespace TDAut

variable {k n : ℕ}

/-! ## Definitions -/

/-- A transversal design `TD(k, n)` on the point set `Fin k × Fin n`.
The group of the point `(i, x)` is `i`. -/
structure TD (k n : ℕ) where
  /-- The blocks, as sets of points. -/
  blocks : Finset (Finset (Fin k × Fin n))
  /-- Every block meets every group in exactly one point. -/
  meets : ∀ B ∈ blocks, ∀ i : Fin k, ∃! x : Fin n, (i, x) ∈ B
  /-- Two points in different groups lie in exactly one block. -/
  pair : ∀ p q : Fin k × Fin n, p.1 ≠ q.1 → ∃! B, B ∈ blocks ∧ p ∈ B ∧ q ∈ B

/-- An automorphism of a transversal design: a permutation of the points that preserves the
partition into groups and maps blocks to blocks. -/
structure IsAut (D : TD k n) (g : Equiv.Perm (Fin k × Fin n)) : Prop where
  grp : ∀ p q : Fin k × Fin n, p.1 = q.1 ↔ (g p).1 = (g q).1
  blk : ∀ B ∈ D.blocks, B.map g.toEmbedding ∈ D.blocks

/-- The image of a block under `g`. -/
def bmap (g : Equiv.Perm (Fin k × Fin n)) (B : Finset (Fin k × Fin n)) :
    Finset (Fin k × Fin n) :=
  B.map g.toEmbedding

/-- The points of group `j`. -/
def groupPts (j : Fin k) : Finset (Fin k × Fin n) := univ.filter (fun q => q.1 = j)

/-- The points of group `j` fixed by `g`. -/
def fixedIn (g : Equiv.Perm (Fin k × Fin n)) (j : Fin k) : Finset (Fin k × Fin n) :=
  (groupPts j).filter (fun q => g q = q)

/-- The blocks through the point `x`. -/
def TD.through (D : TD k n) (x : Fin k × Fin n) : Finset (Finset (Fin k × Fin n)) :=
  D.blocks.filter (fun B => x ∈ B)

/-- The blocks through `x` fixed by `g`. -/
def fixedThrough (D : TD k n) (g : Equiv.Perm (Fin k × Fin n)) (x : Fin k × Fin n) :
    Finset (Finset (Fin k × Fin n)) :=
  (D.through x).filter (fun B => bmap g B = B)

/-- The blocks fixed by `g`. -/
def fixedBlocks (D : TD k n) (g : Equiv.Perm (Fin k × Fin n)) :
    Finset (Finset (Fin k × Fin n)) :=
  D.blocks.filter (fun B => bmap g B = B)

/-- The permutation of the groups induced by `g` (read off at the point `(i, 0)`). -/
def gmap [NeZero n] (g : Equiv.Perm (Fin k × Fin n)) (i : Fin k) : Fin k := (g (i, 0)).1

/-- The groups fixed by `g`. -/
def fixedGroups [NeZero n] (g : Equiv.Perm (Fin k × Fin n)) : Finset (Fin k) :=
  univ.filter (fun i => gmap g i = i)

/-! ## Fixed points of a map of prime order -/

/-- If `f` permutes a finite set `s` and `f^[p] = id` on `s` with `p` prime, then the number of
fixed points of `f` in `s` is congruent to `#s` modulo `p`. -/
theorem card_filter_fixed_modEq {α : Type*} [DecidableEq α] (s : Finset α) (f : α → α)
    (hmaps : ∀ x ∈ s, f x ∈ s) (hinj : ∀ x ∈ s, ∀ y ∈ s, f x = f y → x = y)
    (p : ℕ) [Fact p.Prime] (hper : ∀ x ∈ s, f^[p] x = x) :
    (s.filter (fun x => f x = x)).card ≡ s.card [MOD p] := by
  let F : s → s := fun x => ⟨f x, hmaps x x.2⟩
  have hFinj : Function.Injective F := fun x y hxy =>
    Subtype.ext (hinj x x.2 y y.2 (congrArg Subtype.val hxy))
  let σ : Equiv.Perm s := Equiv.ofBijective F (Finite.injective_iff_bijective.mp hFinj)
  have hit : ∀ (m : ℕ) (x : s), ((σ ^ m) x : α) = f^[m] x := by
    intro m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ← ih x]
      rfl
  have hσ : σ ^ p ^ 1 = 1 := by
    rw [pow_one]
    refine Equiv.ext fun x => Subtype.ext ?_
    rw [hit, Equiv.Perm.one_apply]
    exact hper x x.2
  have key := Equiv.Perm.card_compl_support_modEq hσ
  rw [Fintype.card_coe] at key
  have hcard : (s.filter (fun x => f x = x)).card = σ.supportᶜ.card := by
    refine Finset.card_bij (fun a ha => ⟨a, (mem_filter.1 ha).1⟩) ?_ ?_ ?_
    · intro a ha
      rw [mem_compl, Equiv.Perm.mem_support, not_not]
      exact Subtype.ext (mem_filter.1 ha).2
    · intro a _ b _ h
      exact congrArg Subtype.val h
    · intro b hb
      rw [mem_compl, Equiv.Perm.mem_support, not_not] at hb
      exact ⟨b, mem_filter.2 ⟨b.2, congrArg Subtype.val hb⟩, rfl⟩
  rw [hcard]
  exact key

/-- A numerical consequence: if every `a i` is `≡ r` modulo `p`, the sum is at least
`#s * (r % p)`. -/
theorem card_mul_le_sum_of_modEq {ι : Type*} (s : Finset ι) (a : ι → ℕ) (p r : ℕ)
    (h : ∀ i ∈ s, a i ≡ r [MOD p]) : s.card * (r % p) ≤ ∑ i ∈ s, a i := by
  have := card_nsmul_le_sum s a (r % p) (fun i hi => by
    have hi' := h i hi
    unfold Nat.ModEq at hi'
    rw [← hi']
    exact Nat.mod_le _ _)
  rwa [smul_eq_mul] at this

/-! ## Basic facts about transversal designs -/

namespace TD

variable (D : TD k n)

theorem eq_of_mem {B : Finset (Fin k × Fin n)} (hB : B ∈ D.blocks) {p q : Fin k × Fin n}
    (hp : p ∈ B) (hq : q ∈ B) (h : p.1 = q.1) : p = q := by
  obtain ⟨p1, p2⟩ := p
  obtain ⟨q1, q2⟩ := q
  simp only at h
  subst h
  rw [(D.meets B hB _).unique hp hq]

theorem block_eq {B C : Finset (Fin k × Fin n)} (hB : B ∈ D.blocks) (hC : C ∈ D.blocks)
    {p q : Fin k × Fin n} (hpB : p ∈ B) (hqB : q ∈ B) (hpC : p ∈ C) (hqC : q ∈ C)
    (h : p.1 ≠ q.1) : B = C :=
  (D.pair p q h).unique ⟨hB, hpB, hqB⟩ ⟨hC, hpC, hqC⟩

theorem card_filter_group {B : Finset (Fin k × Fin n)} (hB : B ∈ D.blocks) (j : Fin k) :
    (B.filter (fun q => q.1 = j)).card = 1 := by
  obtain ⟨x, hx, -⟩ := D.meets B hB j
  rw [card_eq_one]
  refine ⟨(j, x), ?_⟩
  ext q
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hq, rfl⟩
    exact D.eq_of_mem hB hq hx rfl
  · rintro rfl
    exact ⟨hx, rfl⟩

end TD

theorem mem_groupPts {j : Fin k} {q : Fin k × Fin n} : q ∈ groupPts j ↔ q.1 = j := by
  simp [groupPts]

theorem card_groupPts (j : Fin k) : (groupPts j : Finset (Fin k × Fin n)).card = n := by
  have : (groupPts j : Finset (Fin k × Fin n)) =
      ({j} : Finset (Fin k)) ×ˢ (univ : Finset (Fin n)) := by
    ext ⟨a, b⟩
    simp [groupPts, eq_comm]
  rw [this, card_product, card_singleton, card_univ, Fintype.card_fin, one_mul]

theorem card_fixedIn_le (g : Equiv.Perm (Fin k × Fin n)) (j : Fin k) :
    (fixedIn g j).card ≤ n :=
  (card_filter_le _ _).trans (card_groupPts j).le

namespace TD

variable (D : TD k n)

/-- Every point lies on exactly `n` blocks (when there are at least two groups). -/
theorem card_through (x : Fin k × Fin n) (j : Fin k) (hj : j ≠ x.1) :
    (D.through x).card = n := by
  have hU : (D.through x).biUnion (fun B => B.filter (fun q => q.1 = j)) = groupPts j := by
    ext q
    simp only [through, groupPts, mem_biUnion, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨B, -, -, h⟩
      exact h
    · intro hq
      obtain ⟨B, ⟨hB, hxB, hqB⟩, -⟩ := D.pair x q (by rw [hq]; exact hj.symm)
      exact ⟨B, ⟨hB, hxB⟩, hqB, hq⟩
  have hdisj : Set.PairwiseDisjoint (↑(D.through x) : Set (Finset (Fin k × Fin n)))
      (fun B : Finset (Fin k × Fin n) => B.filter (fun q => q.1 = j)) := by
    intro B hB C hC hBC
    refine Finset.disjoint_left.2 ?_
    intro q hqB hqC
    simp only [Finset.mem_coe, through, mem_filter] at hB hC hqB hqC
    exact hBC (D.block_eq hB.1 hC.1 hB.2 hqB.1 hC.2 hqC.1 (by rw [hqB.2]; exact hj.symm))
  have h1 := card_biUnion hdisj
  rw [hU, card_groupPts] at h1
  have h2 : ∑ B ∈ D.through x, (B.filter (fun q => q.1 = j)).card = (D.through x).card := by
    rw [sum_congr rfl (fun B (hB : B ∈ D.through x) => D.card_filter_group (mem_filter.1 hB).1 j)]
    simp
  rw [← h2]
  exact h1.symm

end TD

/-! ## Automorphisms -/

variable {D : TD k n} {g : Equiv.Perm (Fin k × Fin n)}

theorem mem_bmap_of_mem {B : Finset (Fin k × Fin n)} {q : Fin k × Fin n} (h : q ∈ B) :
    g q ∈ bmap g B :=
  Finset.mem_map_of_mem _ h

theorem bmap_one (B : Finset (Fin k × Fin n)) : bmap 1 B = B := by
  ext q
  simp only [bmap, Finset.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro h
    exact ⟨q, h, rfl⟩

theorem bmap_iterate (B : Finset (Fin k × Fin n)) (m : ℕ) :
    (bmap g)^[m] B = bmap (g ^ m) B := by
  induction m with
  | zero => rw [pow_zero, bmap_one]; rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [bmap, Finset.map_map]
    congr 1
    refine Function.Embedding.ext fun x => ?_
    show g ((g ^ m) x) = (g ^ (m + 1)) x
    rw [pow_succ', Equiv.Perm.mul_apply]

theorem bmap_pow_eq_self {p : ℕ} (hgp : g ^ p = 1) (B : Finset (Fin k × Fin n)) :
    (bmap g)^[p] B = B := by
  rw [bmap_iterate, hgp, bmap_one]

/-- The number of blocks through a fixed point `x` that are fixed by `g` is `≡ n (mod p)`. -/
theorem IsAut.card_fixedThrough_modEq (hg : IsAut D g) {p : ℕ} [Fact p.Prime]
    (hgp : g ^ p = 1) {x : Fin k × Fin n} (hx : g x = x) (j : Fin k) (hj : j ≠ x.1) :
    (fixedThrough D g x).card ≡ n [MOD p] := by
  have := card_filter_fixed_modEq (D.through x) (bmap g)
    (fun B hB => by
      simp only [TD.through, mem_filter] at hB ⊢
      have hxB := mem_bmap_of_mem (g := g) hB.2
      rw [hx] at hxB
      exact ⟨hg.blk B hB.1, hxB⟩)
    (fun B _ C _ h => Finset.map_injective g.toEmbedding h) p
    (fun B _ => bmap_pow_eq_self hgp B)
  rwa [D.card_through x j hj] at this

/-- **Lemma L1.** If `g` fixes every group and moves the point `P`, then the fixed points
outside the group of `P` number at most `n`. -/
theorem IsAut.sum_fixedIn_le (hg : IsAut D g) (hall : ∀ q : Fin k × Fin n, (g q).1 = q.1)
    {P : Fin k × Fin n} (hP : g P ≠ P) (j0 : Fin k) (hj0 : j0 ≠ P.1) :
    ∑ j ∈ univ.erase P.1, (fixedIn g j).card ≤ n := by
  have hdisj : ((univ.erase P.1 : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint
      (fixedIn g) := by
    intro i _ j _ hij
    refine Finset.disjoint_left.2 ?_
    intro q hqi hqj
    simp only [fixedIn, mem_filter, mem_groupPts] at hqi hqj
    exact hij (hqi.1.symm.trans hqj.1)
  rw [← card_biUnion hdisj]
  set S := (univ.erase P.1).biUnion (fixedIn g) with hS
  have hmemS : ∀ q, q ∈ S ↔ q.1 ≠ P.1 ∧ g q = q := by
    intro q
    simp only [hS, mem_biUnion, mem_erase, mem_univ, and_true, fixedIn, mem_filter,
      mem_groupPts]
    constructor
    · rintro ⟨j, hj, hqj, hgq⟩
      exact ⟨by rwa [hqj], hgq⟩
    · rintro ⟨h1, h2⟩
      exact ⟨q.1, h1, rfl, h2⟩
  have hsub : S ⊆ (D.through P).biUnion (fun B => B ∩ S) := by
    intro q hq
    have hq' := (hmemS q).1 hq
    obtain ⟨B, ⟨hB, hPB, hqB⟩, -⟩ := D.pair P q (Ne.symm hq'.1)
    exact mem_biUnion.2 ⟨B, mem_filter.2 ⟨hB, hPB⟩, mem_inter.2 ⟨hqB, hq⟩⟩
  have hone : ∀ B ∈ D.through P, (B ∩ S).card ≤ 1 := by
    intro B hB
    simp only [TD.through, mem_filter] at hB
    rw [card_le_one]
    intro a ha b hb
    rw [mem_inter, hmemS] at ha hb
    by_cases hab : a.1 = b.1
    · exact D.eq_of_mem hB.1 ha.1 hb.1 hab
    · exfalso
      have h1 : a ∈ bmap g B := by
        have := mem_bmap_of_mem (g := g) ha.1
        rwa [ha.2.2] at this
      have h2 : b ∈ bmap g B := by
        have := mem_bmap_of_mem (g := g) hb.1
        rwa [hb.2.2] at this
      have hfix : bmap g B = B := D.block_eq (hg.blk B hB.1) hB.1 h1 h2 ha.1 hb.1 hab
      have h3 : g P ∈ B := by
        have := mem_bmap_of_mem (g := g) hB.2
        rwa [hfix] at this
      exact hP (D.eq_of_mem hB.1 h3 hB.2 (hall P))
  calc S.card ≤ ((D.through P).biUnion (fun B => B ∩ S)).card := card_le_card hsub
    _ ≤ ∑ B ∈ D.through P, (B ∩ S).card := card_biUnion_le
    _ ≤ (D.through P).card • 1 := sum_le_card_nsmul _ _ _ hone
    _ = n := by rw [D.card_through P j0 hj0, smul_eq_mul, mul_one]

/-- Fixed blocks through distinct points of one group are distinct. -/
theorem pairwiseDisjoint_fixedThrough (i : Fin k) :
    ((fixedIn g i : Finset (Fin k × Fin n)) : Set (Fin k × Fin n)).PairwiseDisjoint
      (fixedThrough D g) := by
  intro x hx y hy hxy
  refine Finset.disjoint_left.2 ?_
  intro B hBx hBy
  simp only [Finset.mem_coe, fixedIn, mem_filter, mem_groupPts] at hx hy
  simp only [fixedThrough, TD.through, mem_filter] at hBx hBy
  exact hxy (D.eq_of_mem hBx.1.1 hBx.1.2 hBy.1.2 (hx.1.trans hy.1.symm))

/-- A block fixed by `g` meets a group fixed by `g` in a fixed point. -/
theorem fixed_of_mem_fixedBlock {B : Finset (Fin k × Fin n)}
    (hB : B ∈ D.blocks) (hBg : bmap g B = B) {q : Fin k × Fin n} (hq : q ∈ B)
    (hgq : (g q).1 = q.1) : g q = q := by
  have := mem_bmap_of_mem (g := g) hq
  rw [hBg] at this
  exact D.eq_of_mem hB this hq hgq

/-- If `g` fixes two distinct groups `i` and `j`, the fixed blocks are in bijection with the
pairs of fixed points of groups `i` and `j`. -/
theorem IsAut.card_fixedBlocks_eq (hg : IsAut D g) {i j : Fin k} (hij : i ≠ j)
    (hi : ∀ q : Fin k × Fin n, q.1 = i → (g q).1 = i)
    (hj : ∀ q : Fin k × Fin n, q.1 = j → (g q).1 = j) :
    (fixedBlocks D g).card = (fixedIn g i).card * (fixedIn g j).card := by
  -- Every fixed block passes through exactly one fixed point of group `i`.
  have h1 : fixedBlocks D g = (fixedIn g i).biUnion (fixedThrough D g) := by
    ext B
    simp only [fixedBlocks, mem_biUnion, fixedThrough, TD.through, fixedIn, mem_filter,
      mem_groupPts]
    constructor
    · rintro ⟨hB, hBg⟩
      obtain ⟨x, hx, -⟩ := D.meets B hB i
      exact ⟨(i, x), ⟨rfl, fixed_of_mem_fixedBlock hB hBg hx (hi _ rfl)⟩, ⟨hB, hx⟩, hBg⟩
    · rintro ⟨x, -, ⟨hB, -⟩, hBg⟩
      exact ⟨hB, hBg⟩
  -- Through a fixed point `x` of group `i`, the fixed blocks correspond to the fixed points
  -- of group `j`.
  have h2 : ∀ x ∈ fixedIn g i, (fixedThrough D g x).card = (fixedIn g j).card := by
    intro x hx
    simp only [fixedIn, mem_filter, mem_groupPts] at hx
    have hU : fixedThrough D g x =
        (fixedIn g j).biUnion (fun y => (fixedThrough D g x).filter (fun B => y ∈ B)) := by
      ext B
      simp only [mem_biUnion, mem_filter]
      constructor
      · intro hB
        have hB' := hB
        simp only [fixedThrough, TD.through, mem_filter] at hB'
        obtain ⟨y, hy, -⟩ := D.meets B hB'.1.1 j
        exact ⟨(j, y), mem_filter.2 ⟨mem_groupPts.2 rfl,
          fixed_of_mem_fixedBlock hB'.1.1 hB'.2 hy (hj _ rfl)⟩, hB, hy⟩
      · rintro ⟨y, -, hB, -⟩
        exact hB
    have hdisj : ((fixedIn g j : Finset (Fin k × Fin n)) : Set (Fin k × Fin n)).PairwiseDisjoint
        (fun y => (fixedThrough D g x).filter (fun B => y ∈ B)) := by
      intro y hy y' hy' hyy'
      refine Finset.disjoint_left.2 ?_
      intro B hB hB'
      simp only [Finset.mem_coe, fixedIn, mem_filter, mem_groupPts] at hy hy'
      simp only [fixedThrough, TD.through, mem_filter] at hB hB'
      exact hyy' (D.eq_of_mem hB.1.1.1 hB.2 hB'.2 (hy.1.trans hy'.1.symm))
    have hone : ∀ y ∈ fixedIn g j,
        ((fixedThrough D g x).filter (fun B => y ∈ B)).card = 1 := by
      intro y hy
      simp only [fixedIn, mem_filter, mem_groupPts] at hy
      have hxy : x.1 ≠ y.1 := by rw [hx.1, hy.1]; exact hij
      obtain ⟨B, ⟨hB, hxB, hyB⟩, huniq⟩ := D.pair x y hxy
      have hBg : bmap g B = B := by
        have hx' := mem_bmap_of_mem (g := g) hxB
        have hy' := mem_bmap_of_mem (g := g) hyB
        rw [hx.2] at hx'
        rw [hy.2] at hy'
        exact D.block_eq (hg.blk B hB) hB hx' hy' hxB hyB hxy
      rw [card_eq_one]
      refine ⟨B, eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩⟩
      · simp only [fixedThrough, TD.through, mem_filter]
        exact ⟨⟨⟨hB, hxB⟩, hBg⟩, hyB⟩
      · intro C hC
        simp only [fixedThrough, TD.through, mem_filter] at hC
        exact huniq C ⟨hC.1.1.1, hC.1.1.2, hC.2⟩
    rw [hU, card_biUnion hdisj, sum_congr rfl hone]
    simp
  rw [h1, card_biUnion (pairwiseDisjoint_fixedThrough i), sum_congr rfl h2, sum_const,
    smul_eq_mul]

section NeZero

variable [NeZero n]

theorem IsAut.fst_apply (hg : IsAut D g) (q : Fin k × Fin n) : (g q).1 = gmap g q.1 :=
  (hg.grp q (q.1, 0)).1 rfl

theorem IsAut.gmap_injective (hg : IsAut D g) : Function.Injective (gmap g) :=
  fun i j h => (hg.grp (i, 0) (j, 0)).2 h

theorem IsAut.gmap_iterate (hg : IsAut D g) (m : ℕ) (i : Fin k) :
    (gmap g)^[m] i = ((g ^ m) (i, 0)).1 := by
  induction m generalizing i with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', Equiv.Perm.mul_apply,
      hg.fst_apply ((g ^ m) (i, 0))]

theorem card_fixedGroups_le (g : Equiv.Perm (Fin k × Fin n)) : (fixedGroups g).card ≤ k :=
  (card_filter_le _ _).trans (by simp)

/-- The number of groups fixed by `g` is `≡ k (mod p)`. -/
theorem IsAut.card_fixedGroups_modEq (hg : IsAut D g) {p : ℕ} [Fact p.Prime]
    (hgp : g ^ p = 1) : (fixedGroups g).card ≡ k [MOD p] := by
  have := card_filter_fixed_modEq (univ : Finset (Fin k)) (gmap g) (fun _ _ => mem_univ _)
    (fun x _ y _ h => hg.gmap_injective h) p
    (fun x _ => by rw [hg.gmap_iterate, hgp]; rfl)
  simpa [fixedGroups] using this

/-- The number of fixed points in a fixed group is `≡ n (mod p)`. -/
theorem IsAut.card_fixedIn_modEq (hg : IsAut D g) {p : ℕ} [Fact p.Prime] (hgp : g ^ p = 1)
    {j : Fin k} (hj : gmap g j = j) : (fixedIn g j).card ≡ n [MOD p] := by
  have := card_filter_fixed_modEq (groupPts j) g
    (fun q hq => by
      rw [mem_groupPts] at hq ⊢
      rw [hg.fst_apply, hq, hj])
    (fun x _ y _ h => g.injective h) p
    (fun q _ => by rw [Equiv.Perm.iterate_eq_pow, hgp]; rfl)
  rwa [card_groupPts] at this

/-- If some group is moved, there are at most `n` fixed blocks. -/
theorem IsAut.card_fixedBlocks_le (hg : IsAut D g) {c : Fin k} (hc : gmap g c ≠ c) :
    (fixedBlocks D g).card ≤ n := by
  have hsub : fixedBlocks D g ⊆
      (groupPts c).biUnion (fun y => (fixedBlocks D g).filter (fun B => y ∈ B)) := by
    intro B hB
    have hB' := (mem_filter.1 hB).1
    obtain ⟨x, hx, -⟩ := D.meets B hB' c
    exact mem_biUnion.2 ⟨(c, x), mem_groupPts.2 rfl, mem_filter.2 ⟨hB, hx⟩⟩
  have hone : ∀ y ∈ (groupPts c : Finset (Fin k × Fin n)),
      ((fixedBlocks D g).filter (fun B => y ∈ B)).card ≤ 1 := by
    intro y hy
    rw [mem_groupPts] at hy
    rw [card_le_one]
    intro B hB C hC
    simp only [fixedBlocks, mem_filter] at hB hC
    have h1 : g y ∈ B := by
      have := mem_bmap_of_mem (g := g) hB.2
      rwa [hB.1.2] at this
    have h2 : g y ∈ C := by
      have := mem_bmap_of_mem (g := g) hC.2
      rwa [hC.1.2] at this
    refine D.block_eq hB.1.1 hC.1.1 hB.2 h1 hC.2 h2 ?_
    rw [hg.fst_apply, hy]
    exact hc.symm
  calc (fixedBlocks D g).card
      ≤ ((groupPts c).biUnion (fun y => (fixedBlocks D g).filter (fun B => y ∈ B))).card :=
        card_le_card hsub
    _ ≤ ∑ y ∈ (groupPts c : Finset (Fin k × Fin n)),
          ((fixedBlocks D g).filter (fun B => y ∈ B)).card := card_biUnion_le
    _ ≤ (groupPts c : Finset (Fin k × Fin n)).card • 1 := sum_le_card_nsmul _ _ _ hone
    _ = n := by rw [card_groupPts, smul_eq_mul, mul_one]

/-- **Lemma L2.** If some group is moved, then for any group `i`, summing the number of fixed
blocks through the fixed points of group `i` gives at most `n`. -/
theorem IsAut.sum_fixedThrough_le (hg : IsAut D g) {c : Fin k} (hc : gmap g c ≠ c)
    (i : Fin k) : ∑ x ∈ fixedIn g i, (fixedThrough D g x).card ≤ n := by
  rw [← card_biUnion (pairwiseDisjoint_fixedThrough i)]
  refine le_trans (card_le_card ?_) (hg.card_fixedBlocks_le hc)
  intro B hB
  obtain ⟨x, -, hx⟩ := mem_biUnion.1 hB
  simp only [fixedThrough, TD.through, mem_filter] at hx
  simp only [fixedBlocks, mem_filter]
  exact ⟨hx.1.1, hx.2⟩

omit [NeZero n] in
/-- If every group has all its points fixed, `g` is the identity. -/
theorem eq_one_of_card_fixedIn (h : ∀ j, (fixedIn g j).card = n) : g = 1 := by
  refine Equiv.ext fun q => ?_
  have hsub : fixedIn g q.1 ⊆ groupPts q.1 := filter_subset _ _
  have heq := eq_of_subset_of_card_le hsub (le_of_eq (by rw [h, card_groupPts]))
  have hq : q ∈ fixedIn g q.1 := by
    rw [heq]
    exact mem_groupPts.2 rfl
  exact (mem_filter.1 hq).2

/-- If `p > k`, every group is fixed. -/
theorem IsAut.gmap_eq_of_lt (hg : IsAut D g) {p : ℕ} [Fact p.Prime] (hgp : g ^ p = 1)
    (hp : k < p) (j : Fin k) : gmap g j = j := by
  have h := hg.card_fixedGroups_modEq hgp
  have hle := card_fixedGroups_le g
  unfold Nat.ModEq at h
  rw [Nat.mod_eq_of_lt (lt_of_le_of_lt hle hp), Nat.mod_eq_of_lt hp] at h
  have huniv := eq_univ_of_card (fixedGroups g) (by rw [h, Fintype.card_fin])
  have hj : j ∈ fixedGroups g := by
    rw [huniv]
    exact mem_univ j
  exact (mem_filter.1 hj).2

end NeZero

/-! ## The case of `TD(8, 12)` -/

section TD812

variable {D : TD 8 12} {g : Equiv.Perm (Fin 8 × Fin 12)}

theorem exists_ne (i : Fin 8) : ∃ j : Fin 8, j ≠ i := by
  by_cases h : i = 0
  · exact ⟨1, by rw [h]; decide⟩
  · exact ⟨0, fun h' => h h'.symm⟩

/-- Facts used when `g` fixes every group. -/
theorem IsAut.case_all_fixed (hg : IsAut D g) {p : ℕ} [Fact p.Prime] (hgp : g ^ p = 1)
    (hg1 : g ≠ 1) (hall : ∀ j, gmap g j = j) :
    ∃ i0 : Fin 8, (∀ j, (fixedIn g j).card ≡ 12 [MOD p]) ∧
      ∑ j ∈ univ.erase i0, (fixedIn g j).card ≤ 12 ∧ (fixedIn g i0).card < 12 := by
  obtain ⟨P, hP⟩ : ∃ P, g P ≠ P := by
    by_contra h
    push Not at h
    exact hg1 (Equiv.ext h)
  obtain ⟨j0, hj0⟩ := exists_ne P.1
  have hall' : ∀ q : Fin 8 × Fin 12, (g q).1 = q.1 := fun q => by rw [hg.fst_apply, hall]
  refine ⟨P.1, fun j => hg.card_fixedIn_modEq hgp (hall j),
    hg.sum_fixedIn_le hall' hP j0 hj0, ?_⟩
  refine lt_of_le_of_ne (card_fixedIn_le g P.1) ?_
  intro h
  have heq := eq_of_subset_of_card_le (show fixedIn g P.1 ⊆ groupPts P.1 from filter_subset _ _)
    (le_of_eq (by rw [h, card_groupPts]))
  have hPm : P ∈ fixedIn g P.1 := by
    rw [heq]
    exact mem_groupPts.2 rfl
  exact hP (mem_filter.1 hPm).2

/-- With `g` fixing every group, `p = 5` and `p = 7` are impossible. -/
theorem IsAut.not_all_fixed (hg : IsAut D g) {p : ℕ} [Fact p.Prime] (hgp : g ^ p = 1)
    (hg1 : g ≠ 1) (hall : ∀ j, gmap g j = j) (hp : p = 5 ∨ p = 7) : False := by
  obtain ⟨i0, hmod, hsum, -⟩ := hg.case_all_fixed hgp hg1 hall
  have h := card_mul_le_sum_of_modEq (univ.erase i0) (fun j => (fixedIn g j).card) p 12
    (fun j _ => hmod j)
  rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h
  rcases hp with rfl | rfl <;> norm_num at h <;> omega

/-- When `g` moves some group: facts for a fixed group `i`. -/
theorem IsAut.case_moved (hg : IsAut D g) {p : ℕ} [Fact p.Prime] (hgp : g ^ p = 1)
    {c : Fin 8} (hc : gmap g c ≠ c) {i : Fin 8} (hi : gmap g i = i) :
    (fixedIn g i).card * (12 % p) ≤ 12 ∧ (fixedIn g i).card ≡ 12 [MOD p] := by
  refine ⟨le_trans ?_ (hg.sum_fixedThrough_le hc i), hg.card_fixedIn_modEq hgp hi⟩
  refine card_mul_le_sum_of_modEq _ _ p 12 (fun x hx => ?_)
  simp only [fixedIn, mem_filter, mem_groupPts] at hx
  have hci : c ≠ x.1 := by
    rw [hx.1]
    exact fun h => hc (h ▸ hi)
  exact hg.card_fixedThrough_modEq hgp hx.2 c hci

/-- **Theorem.** An automorphism of prime order `p` of a `TD(8, 12)` has
`p ∈ {2, 3, 5, 11}`. -/
theorem prime_order (D : TD 8 12) (g : Equiv.Perm (Fin 8 × Fin 12)) (hg : IsAut D g)
    (p : ℕ) (hp : p.Prime) (hgp : g ^ p = 1) (hg1 : g ≠ 1) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 11 := by
  have : Fact p.Prime := ⟨hp⟩
  -- Large primes: every group and every point is fixed.
  have hlarge : ¬ 12 < p := by
    intro hlt
    apply hg1
    refine eq_one_of_card_fixedIn fun j => ?_
    have h := hg.card_fixedIn_modEq hgp (hg.gmap_eq_of_lt hgp (by omega) j)
    unfold Nat.ModEq at h
    rwa [Nat.mod_eq_of_lt (lt_of_le_of_lt (card_fixedIn_le g j) hlt),
      Nat.mod_eq_of_lt hlt] at h
  -- The prime 7.
  have h7 : p ≠ 7 := by
    rintro rfl
    by_cases hall : ∀ j, gmap g j = j
    · exact hg.not_all_fixed hgp hg1 hall (Or.inr rfl)
    · push Not at hall
      obtain ⟨c, hc⟩ := hall
      have hFG := hg.card_fixedGroups_modEq hgp
      unfold Nat.ModEq at hFG
      have hne : (fixedGroups g).Nonempty := by
        rw [← card_pos]
        omega
      obtain ⟨i, hi⟩ := hne
      have hi' := (mem_filter.1 hi).2
      obtain ⟨h1, h2⟩ := hg.case_moved hgp hc hi'
      unfold Nat.ModEq at h2
      norm_num at h1 h2
      omega
  have h2 := hp.two_le
  interval_cases p <;> first | omega | (exfalso; norm_num at hp)

/-- **Theorem.** An automorphism of order 5 of a `TD(8, 12)` fixes exactly 3 groups, and
exactly 2 points in each fixed group. -/
theorem order_five (D : TD 8 12) (g : Equiv.Perm (Fin 8 × Fin 12)) (hg : IsAut D g)
    (hgp : g ^ 5 = 1) (hg1 : g ≠ 1) :
    (fixedGroups g).card = 3 ∧ ∀ i ∈ fixedGroups g, (fixedIn g i).card = 2 := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hmoved : ∃ c, gmap g c ≠ c := by
    by_contra h
    push Not at h
    exact hg.not_all_fixed hgp hg1 h (Or.inl rfl)
  obtain ⟨c, hc⟩ := hmoved
  refine ⟨?_, fun i hi => ?_⟩
  · have hFG := hg.card_fixedGroups_modEq hgp
    unfold Nat.ModEq at hFG
    have hlt : (fixedGroups g).card ≤ 7 := by
      have hsub : fixedGroups g ⊆ univ.erase c := by
        intro j hj
        refine mem_erase.2 ⟨?_, mem_univ _⟩
        rintro rfl
        exact hc (mem_filter.1 hj).2
      have := card_le_card hsub
      rwa [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at this
    norm_num at hFG
    omega
  · obtain ⟨h1, h2⟩ := hg.case_moved hgp hc (mem_filter.1 hi).2
    unfold Nat.ModEq at h2
    norm_num at h1 h2
    omega

/-- An automorphism of order 5 of a `TD(8, 12)` fixes exactly 4 blocks. -/
theorem order_five_fixedBlocks (D : TD 8 12) (g : Equiv.Perm (Fin 8 × Fin 12))
    (hg : IsAut D g) (hgp : g ^ 5 = 1) (hg1 : g ≠ 1) : (fixedBlocks D g).card = 4 := by
  obtain ⟨h3, h2⟩ := order_five D g hg hgp hg1
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 (by omega : 1 < (fixedGroups g).card)
  have hi' := (mem_filter.1 hi).2
  have hj' := (mem_filter.1 hj).2
  rw [hg.card_fixedBlocks_eq hij (fun q hq => by rw [hg.fst_apply, hq, hi'])
    (fun q hq => by rw [hg.fst_apply, hq, hj']), h2 i hi, h2 j hj]

/-- **Theorem.** An automorphism of order 11 of a `TD(8, 12)` fixes every group, and exactly
one point in each group. -/
theorem order_eleven (D : TD 8 12) (g : Equiv.Perm (Fin 8 × Fin 12)) (hg : IsAut D g)
    (hgp : g ^ 11 = 1) (hg1 : g ≠ 1) :
    ∀ i : Fin 8, gmap g i = i ∧ (fixedIn g i).card = 1 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have hall : ∀ j, gmap g j = j := hg.gmap_eq_of_lt hgp (by norm_num)
  obtain ⟨i0, hmod, hsum, hlt⟩ := hg.case_all_fixed hgp hg1 hall
  have hval : ∀ j, (fixedIn g j).card = 1 ∨ (fixedIn g j).card = 12 := by
    intro j
    have h := hmod j
    have hle := card_fixedIn_le g j
    unfold Nat.ModEq at h
    norm_num at h
    omega
  have hone : ∀ j ∈ univ.erase i0, (fixedIn g j).card = 1 := by
    intro j hj
    rcases hval j with h | h
    · exact h
    · exfalso
      have hsplit := add_sum_erase (univ.erase i0) (fun j => (fixedIn g j).card) hj
      have hrest := card_mul_le_sum_of_modEq ((univ.erase i0).erase j)
        (fun j => (fixedIn g j).card) 11 12 (fun j _ => hmod j)
      rw [card_erase_of_mem hj, card_erase_of_mem (mem_univ _), card_univ,
        Fintype.card_fin] at hrest
      norm_num at hrest
      omega
  intro i
  refine ⟨hall i, ?_⟩
  by_cases hi : i = i0
  · subst hi
    rcases hval i with h | h
    · exact h
    · omega
  · exact hone i (mem_erase.2 ⟨hi, mem_univ _⟩)

/-- An automorphism of order 11 of a `TD(8, 12)` fixes exactly one block. -/
theorem order_eleven_fixedBlocks (D : TD 8 12) (g : Equiv.Perm (Fin 8 × Fin 12))
    (hg : IsAut D g) (hgp : g ^ 11 = 1) (hg1 : g ≠ 1) : (fixedBlocks D g).card = 1 := by
  have h := order_eleven D g hg hgp hg1
  have h01 : (0 : Fin 8) ≠ 1 := by decide
  rw [hg.card_fixedBlocks_eq h01 (fun q hq => by rw [hg.fst_apply, hq, (h 0).1])
    (fun q hq => by rw [hg.fst_apply, hq, (h 1).1]), (h 0).2, (h 1).2]

end TD812

end TDAut
