import TD812

/-!
# The automorphism group of a TD(8, 12)

Consequences of `TDAut.prime_order` for the full automorphism group of a `TD(8, 12)`:

* `TDAut.prime_dvd_card_autGroup`: every prime divisor of `|Aut D|` is 2, 3, 5 or 11;
* `TDAut.not_dvd_card_autGroup_25`: `25` does not divide `|Aut D|`;
* `TDAut.not_dvd_card_autGroup_121`: `121` does not divide `|Aut D|`;
* `TDAut.eq_one_of_commute_order_eleven`: an automorphism of order 11 commutes with no
  automorphism of order 3 or 5; in particular (`TDAut.orderOf_ne_33`, `TDAut.orderOf_ne_55`)
  no automorphism has order 33 or 55.

The proofs again count fixed points modulo a prime; the group theory used is Cauchy's theorem,
Sylow's first theorem and the commutativity of groups of order `p ^ 2`, all from Mathlib.
-/

open Finset

namespace TDAut

variable {k n : ℕ} {D : TD k n}

/-! ## Automorphisms form a group -/

theorem IsAut.one (D : TD k n) : IsAut D 1 where
  grp p q := by simp
  blk B hB := by
    show bmap 1 B ∈ D.blocks
    rw [bmap_one]
    exact hB

theorem IsAut.mul {g h : Equiv.Perm (Fin k × Fin n)} (hg : IsAut D g) (hh : IsAut D h) :
    IsAut D (g * h) where
  grp p q := by
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hh.grp p q, hg.grp (h p) (h q)]
  blk B hB := by
    have h1 := hg.blk _ (hh.blk B hB)
    rw [Finset.map_map] at h1
    have h2 : h.toEmbedding.trans g.toEmbedding = (g * h).toEmbedding :=
      Function.Embedding.ext fun x => rfl
    rwa [h2] at h1

theorem IsAut.pow {g : Equiv.Perm (Fin k × Fin n)} (hg : IsAut D g) : ∀ m : ℕ, IsAut D (g ^ m)
  | 0 => by rw [pow_zero]; exact IsAut.one D
  | m + 1 => by rw [pow_succ]; exact (hg.pow m).mul hg

theorem IsAut.inv {g : Equiv.Perm (Fin k × Fin n)} (hg : IsAut D g) : IsAut D g⁻¹ where
  grp p q := by
    have := hg.grp (g⁻¹ p) (g⁻¹ q)
    have e1 : ∀ x, g (g⁻¹ x) = x := fun x => by
      rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    rw [e1, e1] at this
    exact this.symm
  blk B hB := by
    have himg : D.blocks.image (bmap g) = D.blocks := by
      apply eq_of_subset_of_card_le
      · intro C hC
        obtain ⟨C', hC', rfl⟩ := mem_image.1 hC
        exact hg.blk C' hC'
      · exact (card_image_of_injective _ (Finset.map_injective g.toEmbedding)).ge
    rw [← himg] at hB
    obtain ⟨C, hC, rfl⟩ := mem_image.1 hB
    have hinv : (bmap g C).map g⁻¹.toEmbedding = C := by
      rw [bmap, Finset.map_map]
      have : g.toEmbedding.trans g⁻¹.toEmbedding = Function.Embedding.refl _ :=
        Function.Embedding.ext fun x => by simp
      rw [this, Finset.map_refl]
    rw [hinv]
    exact hC

/-- The automorphism group of a transversal design, as a group of permutations of the points. -/
def autGroup (D : TD k n) : Subgroup (Equiv.Perm (Fin k × Fin n)) where
  carrier := {g | IsAut D g}
  mul_mem' ha hb := IsAut.mul ha hb
  one_mem' := IsAut.one D
  inv_mem' ha := IsAut.inv ha

theorem mem_autGroup {g : Equiv.Perm (Fin k × Fin n)} : g ∈ autGroup D ↔ IsAut D g := Iff.rfl

theorem IsAut.gmap_mul [NeZero n] {g : Equiv.Perm (Fin k × Fin n)} (hg : IsAut D g)
    (h : Equiv.Perm (Fin k × Fin n)) (i : Fin k) : gmap (g * h) i = gmap g (gmap h i) := by
  show (g (h (i, 0))).1 = _
  rw [hg.fst_apply]
  rfl

theorem IsAut.gmap_pow [NeZero n] {g : Equiv.Perm (Fin k × Fin n)} (hg : IsAut D g) (m : ℕ)
    (i : Fin k) : gmap (g ^ m) i = (gmap g)^[m] i :=
  (hg.gmap_iterate m i).symm

/-! ## A permutation lemma -/

/-- If `f^[p ^ 2] = id` on a set with fewer than `p ^ 2` elements, then `f^[p] = id`. -/
theorem iterate_prime_of_sq {α : Type*} [Fintype α] (f : α → α) (hf : Function.Injective f)
    (p : ℕ) (hp : p.Prime) (hcard : Fintype.card α < p ^ 2)
    (h : ∀ x, f^[p ^ 2] x = x) (x : α) : f^[p] x = x := by
  obtain ⟨i, j, hij, hfij⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card α + 1) => f^[i] x) (by simp)
  have key : ∀ i j : Fin (Fintype.card α + 1), i < j → f^[i] x = f^[j] x → f^[p] x = x := by
    intro i j hlt heq
    have hlt' : (i : ℕ) < j := hlt
    have hj := j.2
    have hdpos : 0 < (j : ℕ) - i := by omega
    have hdle : (j : ℕ) - i < p ^ 2 := lt_of_le_of_lt (by omega) hcard
    have hper : Function.IsPeriodicPt f ((j : ℕ) - i) x := by
      have : f^[i] (f^[(j : ℕ) - i] x) = f^[i] x := by
        rw [← Function.iterate_add_apply, show (i : ℕ) + ((j : ℕ) - i) = j by omega]
        exact heq.symm
      exact (hf.iterate i) this
    have hper2 : Function.IsPeriodicPt f (p ^ 2) x := h x
    have hgcd := hper.gcd hper2
    have hdvd : ((j : ℕ) - i).gcd (p ^ 2) ∣ p := by
      obtain ⟨e, he, hpe⟩ := (Nat.dvd_prime_pow hp).1 (Nat.gcd_dvd_right ((j : ℕ) - i) (p ^ 2))
      interval_cases e
      · simp [hpe]
      · simp [hpe]
      · exfalso
        have hd : p ^ 2 ∣ (j : ℕ) - i := by
          rw [← hpe]
          exact Nat.gcd_dvd_left _ _
        exact absurd (Nat.le_of_dvd hdpos hd) (not_le.2 hdle)
    exact hgcd.trans_dvd hdvd
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact key i j hlt hfij
  · exact key j i hlt hfij.symm

section TD812

variable {D : TD 8 12} {g h : Equiv.Perm (Fin 8 × Fin 12)}

/-! ## No elements of order 25 or 121 -/

/-- A `TD(8, 12)` has no automorphism of order 25. -/
theorem IsAut.pow_five_eq_one (hg : IsAut D g) (hg25 : g ^ 25 = 1) : g ^ 5 = 1 := by
  by_contra hne
  have h5 : (g ^ 5) ^ 5 = 1 := by rw [← pow_mul]; exact hg25
  have hk := order_five D (g ^ 5) (hg.pow 5) h5 hne
  have hall : ∀ i, gmap (g ^ 5) i = i := by
    intro i
    have := iterate_prime_of_sq (gmap g) hg.gmap_injective 5 (by norm_num) (by simp)
      (fun x => by
        rw [hg.gmap_iterate, show (5 : ℕ) ^ 2 = 25 by norm_num, hg25]
        rfl) i
    rw [hg.gmap_iterate] at this
    exact this
  have huniv : fixedGroups (g ^ 5) = univ := eq_univ_of_forall fun i => by
    simp [fixedGroups, hall i]
  rw [huniv, card_univ, Fintype.card_fin] at hk
  exact absurd hk.1 (by norm_num)

/-- No permutation of the 96 points of a `TD(8, 12)` has order 121. -/
theorem pow_eleven_eq_one (g : Equiv.Perm (Fin 8 × Fin 12)) (hg : g ^ 121 = 1) : g ^ 11 = 1 := by
  refine Equiv.ext fun x => ?_
  have := iterate_prime_of_sq g g.injective 11 (by norm_num) (by simp)
    (fun y => by
      rw [Equiv.Perm.iterate_eq_pow, show (11 : ℕ) ^ 2 = 121 by norm_num, hg]
      rfl) x
  rw [Equiv.Perm.iterate_eq_pow] at this
  exact this

/-! ## Commuting automorphisms of order 5 -/

/-- Two commuting automorphisms of order 5 of a `TD(8, 12)` generate a cyclic group. -/
theorem commute_order_five (hg : IsAut D g) (hh : IsAut D h) (hg5 : g ^ 5 = 1)
    (hh5 : h ^ 5 = 1) (hg1 : g ≠ 1) (hgh : Commute g h) : ∃ a : ℕ, h = g ^ a := by
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨h3, -⟩ := order_five D g hg hg5 hg1
  have hcm : ∀ i, gmap g (gmap h i) = gmap h (gmap g i) := by
    intro i
    rw [← hg.gmap_mul, ← hh.gmap_mul, hgh.eq]
  -- `h` fixes every group fixed by `g`.
  have hfix : ∀ i ∈ fixedGroups g, gmap h i = i := by
    have hmod := card_filter_fixed_modEq (fixedGroups g) (gmap h)
      (fun i hi => by
        simp only [fixedGroups, mem_filter, mem_univ, true_and] at hi ⊢
        rw [hcm, hi])
      (fun x _ y _ hxy => hh.gmap_injective hxy) 5
      (fun x _ => by rw [hh.gmap_iterate, hh5]; rfl)
    rw [h3] at hmod
    have hle : ((fixedGroups g).filter (fun i => gmap h i = i)).card ≤ 3 :=
      (card_filter_le _ _).trans h3.le
    have heq3 : ((fixedGroups g).filter (fun i => gmap h i = i)).card = 3 := by
      unfold Nat.ModEq at hmod
      omega
    have hsub := eq_of_subset_of_card_le (filter_subset _ (fixedGroups g))
      (le_of_eq (by rw [heq3, h3]))
    intro i hi
    rw [← hsub] at hi
    exact (mem_filter.1 hi).2
  -- A group moved by `g`.
  obtain ⟨c, hc⟩ : ∃ c, c ∉ fixedGroups g := by
    by_contra hcon
    push Not at hcon
    rw [eq_univ_of_forall hcon, card_univ, Fintype.card_fin] at h3
    exact absurd h3 (by norm_num)
  have hπ5 : Function.IsPeriodicPt (gmap g) 5 c := by
    show (gmap g)^[5] c = c
    rw [hg.gmap_iterate, hg5]
    rfl
  -- The `g`-orbit of `c` is the set of the five groups moved by `g`.
  let O := (range 5).image (fun m => (gmap g)^[m] c)
  have hOc : O ⊆ (fixedGroups g)ᶜ := by
    intro j hj
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hj
    rw [mem_range] at hm
    rw [mem_compl]
    intro hfj
    apply hc
    have hfx : gmap g ((gmap g)^[m] c) = (gmap g)^[m] c := (mem_filter.1 hfj).2
    have h1 : (gmap g)^[5 - m] ((gmap g)^[m] c) = (gmap g)^[m] c :=
      Function.iterate_fixed hfx _
    rw [← Function.iterate_add_apply, show 5 - m + m = 5 by omega, hπ5.eq] at h1
    simp only [fixedGroups, mem_filter, mem_univ, true_and]
    rw [h1]
    exact hfx
  have hOmod := card_filter_fixed_modEq O (gmap g)
    (fun y hy => by
      obtain ⟨m, -, rfl⟩ := mem_image.1 hy
      refine mem_image.2 ⟨(m + 1) % 5, mem_range.2 (Nat.mod_lt _ (by norm_num)), ?_⟩
      rw [hπ5.iterate_mod_apply, Function.iterate_succ_apply'])
    (fun x _ y _ hxy => hg.gmap_injective hxy) 5
    (fun x _ => by rw [hg.gmap_iterate, hg5]; rfl)
  have hOempty : O.filter (fun y => gmap g y = y) = ∅ := by
    refine filter_eq_empty_iff.2 fun y hy hfy => ?_
    have := mem_compl.1 (hOc hy)
    exact this (mem_filter.2 ⟨mem_univ _, hfy⟩)
  rw [hOempty, card_empty] at hOmod
  have hOne : c ∈ O := mem_image.2 ⟨0, mem_range.2 (by norm_num), rfl⟩
  have hOpos : 0 < O.card := card_pos.2 ⟨c, hOne⟩
  have hcompl : ((fixedGroups g)ᶜ).card = 5 := by
    rw [card_compl, Fintype.card_fin, h3]
  have hOcard : O.card = 5 := by
    have := card_le_card hOc
    unfold Nat.ModEq at hOmod
    omega
  have hOeq : O = (fixedGroups g)ᶜ := eq_of_subset_of_card_le hOc (by rw [hcompl, hOcard])
  -- `h` maps `c` into the orbit of `c`.
  have hhc : gmap h c ∈ O := by
    rw [hOeq, mem_compl]
    intro hmem
    apply hc
    have h1 := hfix _ hmem
    have h2 := hh.gmap_injective h1
    rw [h2] at hmem
    exact hmem
  obtain ⟨m, hm, hmc⟩ := mem_image.1 hhc
  rw [mem_range] at hm
  -- The automorphism `g ^ (5 - m) * h` fixes `c` and the three groups fixed by `g`.
  set q := g ^ (5 - m) * h with hq
  have hqaut : IsAut D q := (hg.pow _).mul hh
  have hq5 : q ^ 5 = 1 := by
    rw [hq, (hgh.pow_left (5 - m)).mul_pow, ← pow_mul, mul_comm, pow_mul, hg5, one_pow,
      hh5, one_mul]
  have hqc : gmap q c = c := by
    rw [hq, (hg.pow _).gmap_mul, ← hmc, hg.gmap_pow, ← Function.iterate_add_apply,
      show 5 - m + m = 5 by omega, hπ5.eq]
  have hqfix : ∀ i ∈ fixedGroups g, gmap q i = i := by
    intro i hi
    rw [hq, (hg.pow _).gmap_mul, hfix i hi, hg.gmap_pow]
    exact Function.iterate_fixed (mem_filter.1 hi).2 _
  by_cases hq1 : q = 1
  · refine ⟨m, ?_⟩
    have hinv := eq_inv_of_mul_eq_one_right hq1
    rw [hinv]
    apply inv_eq_of_mul_eq_one_left
    rw [← pow_add, show m + (5 - m) = 5 by omega, hg5]
  · exfalso
    obtain ⟨hq3, -⟩ := order_five D q hqaut hq5 hq1
    have hsub : insert c (fixedGroups g) ⊆ fixedGroups q := by
      intro i hi
      rw [mem_insert] at hi
      simp only [fixedGroups, mem_filter, mem_univ, true_and]
      rcases hi with rfl | hi
      · exact hqc
      · exact hqfix i hi
    have := card_le_card hsub
    rw [card_insert_of_notMem hc, h3, hq3] at this
    omega

/-! ## Commuting automorphisms of order 11 -/

/-- Two commuting automorphisms of order 11 of a `TD(8, 12)` generate a cyclic group. -/
theorem commute_order_eleven (hg : IsAut D g) (hh : IsAut D h) (hg11 : g ^ 11 = 1)
    (hh11 : h ^ 11 = 1) (hg1 : g ≠ 1) (hgh : Commute g h) : ∃ a : ℕ, h = g ^ a := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  by_cases hh1 : h = 1
  · exact ⟨0, by rw [hh1, pow_zero]⟩
  have hgall := order_eleven D g hg hg11 hg1
  have hhall := order_eleven D h hh hh11 hh1
  have hgfst : ∀ y : Fin 8 × Fin 12, (g y).1 = y.1 := fun y => by
    rw [hg.fst_apply, (hgall y.1).1]
  have hhfst : ∀ y : Fin 8 × Fin 12, (h y).1 = y.1 := fun y => by
    rw [hh.fst_apply, (hhall y.1).1]
  obtain ⟨z, hz⟩ := card_eq_one.1 (hgall 0).2
  have hzmem : z ∈ fixedIn g 0 := by rw [hz]; exact mem_singleton_self z
  simp only [fixedIn, mem_filter, mem_groupPts] at hzmem
  have hfix0 : ∀ y : Fin 8 × Fin 12, y.1 = 0 → g y = y → y = z := by
    intro y hy hgy
    have : y ∈ fixedIn g 0 := mem_filter.2 ⟨mem_groupPts.2 hy, hgy⟩
    rw [hz] at this
    exact mem_singleton.1 this
  have hgh' : ∀ y, g (h y) = h (g y) := fun y => by
    rw [← Equiv.Perm.mul_apply, hgh.eq, Equiv.Perm.mul_apply]
  have hhz : h z = z := hfix0 _ (by rw [hhfst]; exact hzmem.1) (by rw [hgh', hzmem.2])
  have hgz : ∀ m, g^[m] z = z := Function.iterate_fixed hzmem.2
  -- A point of group 0 other than `z`.
  obtain ⟨x0, hx0⟩ : ((groupPts 0 : Finset (Fin 8 × Fin 12)).erase z).Nonempty := by
    rw [← card_pos, card_erase_of_mem (mem_groupPts.2 hzmem.1), card_groupPts]
    norm_num
  have hx0z : x0 ≠ z := (mem_erase.1 hx0).1
  have hx00 : x0.1 = 0 := mem_groupPts.1 (mem_erase.1 hx0).2
  have hper : Function.IsPeriodicPt g 11 x0 := by
    show (⇑g)^[11] x0 = x0
    rw [Equiv.Perm.iterate_eq_pow, hg11]
    rfl
  have hiter_fst : ∀ m, (g^[m] x0).1 = 0 := by
    intro m
    induction m with
    | zero => exact hx00
    | succ m ih => rw [Function.iterate_succ_apply', hgfst, ih]
  -- The orbit of `x0` is group 0 minus `z`.
  let O := (range 11).image (fun m => g^[m] x0)
  have hOsub : O ⊆ (groupPts 0).erase z := by
    intro y hy
    obtain ⟨m, hm, rfl⟩ := mem_image.1 hy
    rw [mem_range] at hm
    refine mem_erase.2 ⟨?_, mem_groupPts.2 (hiter_fst m)⟩
    intro hmz
    apply hx0z
    have h1 : g^[11 - m] (g^[m] x0) = g^[11 - m] z := by rw [hmz]
    rw [← Function.iterate_add_apply, show 11 - m + m = 11 by omega, hper.eq, hgz] at h1
    exact h1
  have hOmod := card_filter_fixed_modEq O g
    (fun y hy => by
      obtain ⟨m, -, rfl⟩ := mem_image.1 hy
      refine mem_image.2 ⟨(m + 1) % 11, mem_range.2 (Nat.mod_lt _ (by norm_num)), ?_⟩
      rw [hper.iterate_mod_apply, Function.iterate_succ_apply'])
    (fun x _ y _ hxy => g.injective hxy) 11
    (fun x _ => by rw [Equiv.Perm.iterate_eq_pow, hg11]; rfl)
  have hOempty : O.filter (fun y => g y = y) = ∅ := by
    refine filter_eq_empty_iff.2 fun y hy hgy => ?_
    have hy' := mem_erase.1 (hOsub hy)
    exact hy'.1 (hfix0 y (mem_groupPts.1 hy'.2) hgy)
  rw [hOempty, card_empty] at hOmod
  have hOpos : 0 < O.card := card_pos.2 ⟨x0, mem_image.2 ⟨0, mem_range.2 (by norm_num), rfl⟩⟩
  have hEcard : ((groupPts 0 : Finset (Fin 8 × Fin 12)).erase z).card = 11 := by
    rw [card_erase_of_mem (mem_groupPts.2 hzmem.1), card_groupPts]
  have hOcard : O.card = 11 := by
    have := card_le_card hOsub
    unfold Nat.ModEq at hOmod
    omega
  have hOeq : O = (groupPts 0).erase z := eq_of_subset_of_card_le hOsub (by rw [hEcard, hOcard])
  -- `h x0` lies in the orbit of `x0`.
  have hhx0 : h x0 ∈ O := by
    rw [hOeq]
    refine mem_erase.2 ⟨fun hxz => hx0z (h.injective (hxz.trans hhz.symm)), ?_⟩
    rw [mem_groupPts, hhfst, hx00]
  obtain ⟨m, hm, hmx⟩ := mem_image.1 hhx0
  rw [mem_range] at hm
  -- The automorphism `g ^ (11 - m) * h` fixes `x0` and `z`.
  set q := g ^ (11 - m) * h with hq
  have hqaut : IsAut D q := (hg.pow _).mul hh
  have hq11 : q ^ 11 = 1 := by
    rw [hq, (hgh.pow_left (11 - m)).mul_pow, ← pow_mul, mul_comm, pow_mul, hg11, one_pow,
      hh11, one_mul]
  have hqx0 : q x0 = x0 := by
    rw [hq, Equiv.Perm.mul_apply, ← hmx, ← Equiv.Perm.iterate_eq_pow,
      ← Function.iterate_add_apply, show 11 - m + m = 11 by omega, hper.eq]
  have hqz : q z = z := by
    rw [hq, Equiv.Perm.mul_apply, hhz, ← Equiv.Perm.iterate_eq_pow, hgz]
  by_cases hq1 : q = 1
  · refine ⟨m, ?_⟩
    have hinv := eq_inv_of_mul_eq_one_right hq1
    rw [hinv]
    apply inv_eq_of_mul_eq_one_left
    rw [← pow_add, show m + (11 - m) = 11 by omega, hg11]
  · exfalso
    have hq0 := ((order_eleven D q hqaut hq11 hq1) 0).2
    have hsub : ({x0, z} : Finset (Fin 8 × Fin 12)) ⊆ fixedIn q 0 := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact mem_filter.2 ⟨mem_groupPts.2 hx00, hqx0⟩
      · exact mem_filter.2 ⟨mem_groupPts.2 hzmem.1, hqz⟩
    have := card_le_card hsub
    rw [card_pair hx0z, hq0] at this
    omega

/-! ## The centralizer of an automorphism of order 11 -/

/-- An automorphism of order 11 of a `TD(8, 12)` commutes with no automorphism of order 3
or 5. -/
theorem eq_one_of_commute_order_eleven {k : Equiv.Perm (Fin 8 × Fin 12)} (hh : IsAut D h)
    (hk : IsAut D k) (hh11 : h ^ 11 = 1) (hh1 : h ≠ 1) (hhk : Commute h k)
    (hq : k ^ 3 = 1 ∨ k ^ 5 = 1) : k = 1 := by
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  have hall := order_eleven D h hh hh11 hh1
  have hhfst : ∀ y : Fin 8 × Fin 12, (h y).1 = y.1 := fun y => by
    rw [hh.fst_apply, (hall y.1).1]
  have hhk' : ∀ y, h (k y) = k (h y) := fun y => by
    rw [← Equiv.Perm.mul_apply, hhk.eq, Equiv.Perm.mul_apply]
  -- In a group fixed by `k`, `k` fixes 1 or 12 points.
  have key : ∀ i, gmap k i = i → (fixedIn k i).card = 1 ∨ (fixedIn k i).card = 12 := by
    intro i hi
    obtain ⟨z, hz⟩ := card_eq_one.1 (hall i).2
    have hzmem : z ∈ fixedIn h i := by rw [hz]; exact mem_singleton_self z
    simp only [fixedIn, mem_filter, mem_groupPts] at hzmem
    have hfixi : ∀ y : Fin 8 × Fin 12, y.1 = i → h y = y → y = z := by
      intro y hy hgy
      have : y ∈ fixedIn h i := mem_filter.2 ⟨mem_groupPts.2 hy, hgy⟩
      rw [hz] at this
      exact mem_singleton.1 this
    have hkz : k z = z := hfixi _ (by rw [hk.fst_apply, hzmem.1, hi]) (by rw [hhk', hzmem.2])
    have hmod := card_filter_fixed_modEq (fixedIn k i) h
      (fun y hy => by
        simp only [fixedIn, mem_filter, mem_groupPts] at hy ⊢
        exact ⟨by rw [hhfst, hy.1], by rw [← hhk', hy.2]⟩)
      (fun x _ y _ hxy => h.injective hxy) 11
      (fun x _ => by rw [Equiv.Perm.iterate_eq_pow, hh11]; rfl)
    have hone : (fixedIn k i).filter (fun y => h y = y) = {z} := by
      ext y
      simp only [mem_filter, mem_singleton, fixedIn, mem_groupPts]
      constructor
      · rintro ⟨⟨hy1, -⟩, hy2⟩
        exact hfixi y hy1 hy2
      · rintro rfl
        exact ⟨⟨hzmem.1, hkz⟩, hzmem.2⟩
    rw [hone, card_singleton] at hmod
    have hle := card_fixedIn_le k i
    unfold Nat.ModEq at hmod
    omega
  by_contra hk1
  rcases hq with hk3 | hk5
  · -- Order 3: at least two fixed groups, each fixed pointwise.
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    have hFG := hk.card_fixedGroups_modEq hk3
    unfold Nat.ModEq at hFG
    have hpt : ∀ i, gmap k i = i → (fixedIn k i).card = 12 := by
      intro i hi
      have h3 := hk.card_fixedIn_modEq hk3 hi
      unfold Nat.ModEq at h3
      rcases key i hi with h1 | h1 <;> omega
    by_cases hallk : ∀ i, gmap k i = i
    · exact hk1 (eq_one_of_card_fixedIn fun i => hpt i (hallk i))
    · push Not at hallk
      obtain ⟨c, hc⟩ := hallk
      obtain ⟨i, hi, j, hj, hij⟩ :=
        Finset.one_lt_card.1 (by norm_num at hFG; omega : 1 < (fixedGroups k).card)
      have hi' := (mem_filter.1 hi).2
      have hj' := (mem_filter.1 hj).2
      have hblocks := hk.card_fixedBlocks_eq hij (fun q hq => by rw [hk.fst_apply, hq, hi'])
        (fun q hq => by rw [hk.fst_apply, hq, hj'])
      rw [hpt i hi', hpt j hj'] at hblocks
      have := hk.card_fixedBlocks_le hc
      omega
  · -- Order 5: a fixed group with exactly 2 fixed points.
    obtain ⟨h3, h2⟩ := order_five D k hk hk5 hk1
    obtain ⟨i, hi⟩ := card_pos.1 (by omega : 0 < (fixedGroups k).card)
    have := key i (mem_filter.1 hi).2
    rw [h2 i hi] at this
    omega

/-- No automorphism of a `TD(8, 12)` has order 55. -/
theorem orderOf_ne_55 (hg : IsAut D g) : orderOf g ≠ 55 := by
  intro h55
  have hpow : g ^ 55 = 1 := h55 ▸ pow_orderOf_eq_one g
  have h11 : (g ^ 5) ^ 11 = 1 := by rw [← pow_mul]; exact hpow
  have h5 : (g ^ 11) ^ 5 = 1 := by rw [← pow_mul]; exact hpow
  have hne : g ^ 5 ≠ 1 := fun h1 => by
    have := Nat.le_of_dvd (by norm_num) (h55 ▸ orderOf_dvd_of_pow_eq_one h1)
    omega
  have hne' : g ^ 11 ≠ 1 := fun h1 => by
    have := Nat.le_of_dvd (by norm_num) (h55 ▸ orderOf_dvd_of_pow_eq_one h1)
    omega
  exact hne' (eq_one_of_commute_order_eleven (hg.pow 5) (hg.pow 11) h11 hne
    (Commute.pow_pow_self g 5 11) (Or.inr h5))

/-- No automorphism of a `TD(8, 12)` has order 33. -/
theorem orderOf_ne_33 (hg : IsAut D g) : orderOf g ≠ 33 := by
  intro h33
  have hpow : g ^ 33 = 1 := h33 ▸ pow_orderOf_eq_one g
  have h11 : (g ^ 3) ^ 11 = 1 := by rw [← pow_mul]; exact hpow
  have h3 : (g ^ 11) ^ 3 = 1 := by rw [← pow_mul]; exact hpow
  have hne : g ^ 3 ≠ 1 := fun h1 => by
    have := Nat.le_of_dvd (by norm_num) (h33 ▸ orderOf_dvd_of_pow_eq_one h1)
    omega
  have hne' : g ^ 11 ≠ 1 := fun h1 => by
    have := Nat.le_of_dvd (by norm_num) (h33 ▸ orderOf_dvd_of_pow_eq_one h1)
    omega
  exact hne' (eq_one_of_commute_order_eleven (hg.pow 3) (hg.pow 11) h11 hne
    (Commute.pow_pow_self g 3 11) (Or.inl h3))

/-! ## The order of the automorphism group -/

/-- Every prime divisor of the order of the automorphism group of a `TD(8, 12)` is 2, 3, 5
or 11. -/
theorem prime_dvd_card_autGroup (D : TD 8 12) (p : ℕ) (hp : p.Prime)
    (hdvd : p ∣ Nat.card (autGroup D)) : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 11 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' p hdvd
  have hx1 : x ^ p = 1 := by rw [← hx]; exact pow_orderOf_eq_one x
  have hxp : (x : Equiv.Perm (Fin 8 × Fin 12)) ^ p = 1 := by
    rw [← Subgroup.coe_pow, hx1, Subgroup.coe_one]
  have hxne : (x : Equiv.Perm (Fin 8 × Fin 12)) ≠ 1 := by
    intro h1
    have : x = 1 := Subtype.ext h1
    rw [this, orderOf_one] at hx
    exact hp.one_lt.ne hx
  exact prime_order D x x.2 p hp hxp hxne

/-- A subgroup of order `p ^ 2` of the automorphism group, viewed inside the permutations. -/
theorem exists_subgroup_sq (D : TD 8 12) (p : ℕ) [Fact p.Prime]
    (hdvd : p ^ 2 ∣ Nat.card (autGroup D)) :
    ∃ L : Subgroup (Equiv.Perm (Fin 8 × Fin 12)), L ≤ autGroup D ∧ Nat.card L = p ^ 2 ∧
      ∀ a ∈ L, ∀ b ∈ L, Commute a b := by
  obtain ⟨K, hK⟩ := Sylow.exists_subgroup_card_pow_prime p hdvd
  refine ⟨K.map (autGroup D).subtype, Subgroup.map_subtype_le K, ?_, ?_⟩
  · rw [Subgroup.card_map_of_injective (Subgroup.subtype_injective _), hK]
  · have hcomm := IsPGroup.isMulCommutative_of_card_eq_prime_sq
      ((Subgroup.card_map_of_injective (Subgroup.subtype_injective _)).trans hK :
        Nat.card (K.map (autGroup D).subtype) = p ^ 2)
    intro a ha b hb
    have := hcomm.is_comm.comm (⟨a, ha⟩ : K.map (autGroup D).subtype) ⟨b, hb⟩
    exact congrArg Subtype.val this

/-- If every element of an abelian group of order `p ^ 2` satisfies `x ^ p = 1`, and any two
of its elements of order `p` generate a cyclic group, we get a contradiction. -/
theorem false_of_sq (L : Subgroup (Equiv.Perm (Fin 8 × Fin 12))) (p : ℕ) [hp : Fact p.Prime]
    (hL : Nat.card L = p ^ 2) (hpow : ∀ a ∈ L, a ^ p = 1)
    (hcyc : ∀ a ∈ L, ∀ b ∈ L, a ≠ 1 → ∃ m : ℕ, b = a ^ m) : False := by
  have hbot : L ≠ ⊥ := by
    intro h
    rw [← Subgroup.card_eq_one, hL] at h
    have := hp.out.one_lt
    have : 1 < p ^ 2 := Nat.one_lt_pow (by norm_num) this
    omega
  obtain ⟨⟨a, ha⟩, ha1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hbot
  have ha1' : a ≠ 1 := fun h => ha1 (Subtype.ext h)
  have hle : L ≤ Subgroup.zpowers a := by
    intro b hb
    obtain ⟨m, rfl⟩ := hcyc a ha b hb ha1'
    exact Subgroup.npow_mem_zpowers a m
  have h1 := Subgroup.card_le_of_le hle
  rw [Nat.card_zpowers, hL] at h1
  have h2 := Nat.le_of_dvd hp.out.pos (orderOf_dvd_of_pow_eq_one (hpow a ha))
  have h3 : p < p ^ 2 := by
    have := hp.out.two_le
    nlinarith
  omega

/-- `25` does not divide the order of the automorphism group of a `TD(8, 12)`. -/
theorem not_dvd_card_autGroup_25 (D : TD 8 12) : ¬ 25 ∣ Nat.card (autGroup D) := by
  intro hdvd
  have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  obtain ⟨L, hLaut, hL, hcomm⟩ := exists_subgroup_sq D 5 (by norm_num; exact hdvd)
  have hpow : ∀ a ∈ L, a ^ 5 = 1 := by
    intro a ha
    have h25 : a ^ 25 = 1 := by
      have := pow_card_eq_one' (x := (⟨a, ha⟩ : L))
      rw [hL] at this
      exact congrArg Subtype.val this
    exact (hLaut ha).pow_five_eq_one h25
  exact false_of_sq L 5 hL hpow fun a ha b hb ha1 =>
    commute_order_five (hLaut ha) (hLaut hb) (hpow a ha) (hpow b hb) ha1 (hcomm a ha b hb)

/-- `121` does not divide the order of the automorphism group of a `TD(8, 12)`. -/
theorem not_dvd_card_autGroup_121 (D : TD 8 12) : ¬ 121 ∣ Nat.card (autGroup D) := by
  intro hdvd
  have : Fact (Nat.Prime 11) := ⟨by norm_num⟩
  obtain ⟨L, hLaut, hL, hcomm⟩ := exists_subgroup_sq D 11 (by norm_num; exact hdvd)
  have hpow : ∀ a ∈ L, a ^ 11 = 1 := by
    intro a ha
    have h121 : a ^ 121 = 1 := by
      have := pow_card_eq_one' (x := (⟨a, ha⟩ : L))
      rw [hL] at this
      exact congrArg Subtype.val this
    exact pow_eleven_eq_one a h121
  exact false_of_sq L 11 hL hpow fun a ha b hb ha1 =>
    commute_order_eleven (hLaut ha) (hLaut hb) (hpow a ha) (hpow b hb) ha1 (hcomm a ha b hb)

end TD812

end TDAut
