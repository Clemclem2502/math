import FormalConjectures.ErdosProblems.«101»

/-!
# Erdős Problem 101: the trivial O(n²) bound

The open problem (formal-conjectures, `Erdos101.erdos_101`) asks to show that the
maximum number of 4-point lines among n points, no five collinear, is o(n²).
This file proves only the classical, easy bound: it is at most n²/12, hence O(n²).
It does not solve the problem.
-/

open EuclideanGeometry

namespace Erdos101Partial

/-- The trivial bound: a finite set of `n` points has at most `n² / 12` lines
through exactly four of its points (each such line uses 12 ordered pairs of
distinct points, and two distinct points lie on only one line). -/
theorem twelve_mul_ncard_le (S : Set ℝ²) (hS : S.Finite) :
    12 * (linesWithPointsFor 4 S).ncard ≤ S.ncard ^ 2 := by
  classical
  set T := hS.toFinset with hT
  -- every counted line is spanned by two points of `T`
  have hsub : linesWithPointsFor 4 S ⊆
      (T.offDiag.image (fun x => affineSpan ℝ ({x.1, x.2} : Set ℝ²)) : Set _) := by
    rintro L ⟨⟨p, hp, q, hq, hpq, rfl⟩, -⟩
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_offDiag, hT,
      Set.Finite.mem_toFinset, Prod.exists]
    exact ⟨p, q, ⟨hp, hq, hpq⟩, rfl⟩
  have hfin : (linesWithPointsFor 4 S).Finite := (Finset.finite_toSet _).subset hsub
  set F := hfin.toFinset
  let P : AffineSubspace ℝ ℝ² → Finset (ℝ² × ℝ²) := fun L => (T.filter (· ∈ L)).offDiag
  have hcard : ∀ L ∈ F, (P L).card = 12 := by
    intro L hL
    rw [Set.Finite.mem_toFinset] at hL
    have h4 : (T.filter (· ∈ L)).card = 4 := by
      rw [← hL.2, ← Set.ncard_coe_finset]
      congr 1
      ext x; simp [hT, and_comm]
    simp only [P, Finset.offDiag_card, h4]
  have hdisj : (F : Set (AffineSubspace ℝ ℝ²)).PairwiseDisjoint P := by
    intro L hL L' hL' hne
    show Disjoint (P L) (P L')
    rw [Finset.disjoint_left]
    rintro ⟨p, q⟩ h h'
    simp only [P, Finset.mem_offDiag, Finset.mem_filter] at h h'
    apply hne
    rw [Finset.mem_coe, Set.Finite.mem_toFinset] at hL hL'
    obtain ⟨⟨a, -, b, -, hab, rfl⟩, -⟩ := hL
    obtain ⟨⟨c, -, d, -, hcd, rfl⟩, -⟩ := hL'
    rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne h.1.2 h.2.1.2 h.2.2,
      ← affineSpan_pair_eq_of_mem_of_mem_of_ne h'.1.2 h'.2.1.2 h'.2.2]
  have hle : F.biUnion P ⊆ T.offDiag := by
    intro x hx
    simp only [Finset.mem_biUnion, P, Finset.mem_offDiag, Finset.mem_filter] at hx ⊢
    obtain ⟨_, -, h⟩ := hx
    exact ⟨h.1.1, h.2.1.1, h.2.2⟩
  have key := Finset.card_le_card hle
  rw [Finset.card_biUnion hdisj, Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul,
    Finset.offDiag_card] at key
  have hn : S.ncard = T.card := by rw [hT, Set.ncard_eq_toFinset_card S hS]
  have hF : (linesWithPointsFor 4 S).ncard = F.card := Set.ncard_eq_toFinset_card _ hfin
  rw [hF, hn, mul_comm]
  calc F.card * 12 ≤ T.card * T.card - T.card := key
    _ ≤ T.card * T.card := Nat.sub_le _ _
    _ = T.card ^ 2 := (sq _).symm

/-- Hence the maximum in Erdős Problem 101 is at most `n² / 12`. -/
theorem twelve_mul_max_le (n : ℕ) : 12 * Erdos101.numLinesWithFourPointMax n ≤ n ^ 2 := by
  unfold Erdos101.numLinesWithFourPointMax
  have hbdd : BddAbove {x | ∃ (S : Set ℝ²) (_ : S.ncard = n) (_ : S.Finite)
      (_ : NonCollinearFor 5 S), (linesWithPointsFor 4 S).ncard = x} := by
    refine ⟨n ^ 2, ?_⟩
    rintro _ ⟨S, rfl, hS, -, rfl⟩
    have := twelve_mul_ncard_le S hS
    omega
  rcases Set.eq_empty_or_nonempty {x | ∃ (S : Set ℝ²) (_ : S.ncard = n) (_ : S.Finite)
      (_ : NonCollinearFor 5 S), (linesWithPointsFor 4 S).ncard = x} with h | h
  · rw [h, csSup_empty]; simp
  · obtain ⟨S, hn, hS, -, hx⟩ := Nat.sSup_mem h hbdd
    rw [← hx, ← hn]
    exact twelve_mul_ncard_le S hS

/-- The `O(n²)` version of Erdős Problem 101 (the open problem asks for `o(n²)`). -/
theorem erdos_101_bigO : (fun n => (Erdos101.numLinesWithFourPointMax n : ℝ)) =O[Filter.atTop]
    (fun n => (n : ℝ) ^ 2) := by
  refine Asymptotics.IsBigO.of_bound (1 / 12) (Filter.Eventually.of_forall fun n => ?_)
  have h := twelve_mul_max_le n
  have h' : (12 : ℝ) * Erdos101.numLinesWithFourPointMax n ≤ (n : ℝ) ^ 2 := by exact_mod_cast h
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  linarith

end Erdos101Partial
