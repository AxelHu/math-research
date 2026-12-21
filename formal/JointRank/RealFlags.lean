import JointRank.Knots

/-!
# Lossless bound at real thresholds

Only rank identities at the actual thresholds are used. Dilating the input,
output, and factor widths together gives integer grids of unbounded fineness.
The signed rounding allowance is independent of the grid.
-/

open Finset

noncomputable section

namespace JointRank

variable {I O A : Type*} [Fintype I] [Fintype O] [Fintype A]

/-- Rank identities at every positive threshold up to and including L. -/
structure ContinuousFlag (l : I → ℝ) (m : O → ℝ) (u : A → ℝ) (L : ℝ)
    (r B : Finset A → ℕ) : Prop where
  output : ∀ x, x ∈ Set.Ioc 0 L → r (realRemoved u x) = realLost m x
  joint : ∀ x, x ∈ Set.Ioc 0 L → B (realRemoved u x) = r (realRemoved u x) + realRemaining l x

def dilate (a : ℝ) (w : I → ℝ) (i : I) : ℝ := a * w i

theorem dilate_removed (w : I → ℝ) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    realRemoved (dilate a w) x = realRemoved w (x / a) := by
  ext i
  simp only [realRemoved, mem_filter, mem_univ, true_and, dilate, lt_div_iff₀ ha, mul_comm a]

theorem dilate_remaining (w : I → ℝ) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    realRemaining (dilate a w) x = realRemaining w (x / a) := by
  unfold realRemaining
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, dilate, div_le_iff₀ ha, mul_comm a]

omit [Fintype I] in
theorem dilate_le {a L : ℝ} {N : ℕ} {w : I → ℝ} (ha : 0 < a) (haL : a * L = N)
    (hw : ∀ i, w i ∈ Set.Icc 0 L) (i : I) :
    dilate a w i ∈ Set.Icc (0 : ℝ) N :=
  ⟨mul_nonneg ha.le (hw i).1, (mul_le_mul_of_nonneg_left (hw i).2 ha.le).trans_eq haL⟩

/-- The exact rescaling identity even for arbitrary signed t and s. -/
theorem dilate_paid (l : I → ℝ) (m : O → ℝ) (t : ℝ) (s u : A → ℝ) (L h : ℝ)
    {a : ℝ} (ha : 0 ≤ a) :
    realPaid (dilate a l) (dilate a m) t s (dilate a u) (a * L) (a * h) =
      a * realPaid l m t s u L h := by
  have hm : (∑ i, dilate a m i) = a * ∑ i, m i := by
    rw [mul_sum]
    rfl
  have hu : (∑ i, s i * dilate a u i) = a * ∑ i, s i * u i := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    unfold dilate
    ring
  have hl : (∑ i, max (a * h - dilate a l i) 0) = a * ∑ i, max (h - l i) 0 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    rw [mul_max_of_nonneg _ _ ha, mul_zero, mul_sub, dilate]
  unfold realPaid
  rw [hm, hu, hl]
  ring

section Refinement

variable {l : I → ℝ} {m : O → ℝ} {u : A → ℝ} {L : ℝ} {r B : Finset A → ℕ}

private theorem threshold_mem {a : ℝ} {N : ℕ} (ha : 0 < a) (haL : a * L = N)
    (j : ℕ) (hj : 1 ≤ j) (hjN : j ≤ N) : (j : ℝ) / a ∈ Set.Ioc 0 L := by
  refine ⟨div_pos (Nat.cast_pos.mpr hj) ha, (div_le_iff₀ ha).mpr ?_⟩
  rw [mul_comm, haL]
  exact Nat.cast_le.mpr hjN

theorem ContinuousFlag.onGrid (hr : ContinuousFlag l m u L r B)
    {a : ℝ} {N : ℕ} (ha : 0 < a) (haL : a * L = N) :
    OnGrid (dilate a l) (dilate a m) (dilate a u) N r B := by
  constructor
  · intro j hj hjN
    rw [dilate_removed u ha, realLost, dilate_removed m ha,
      hr.output _ (threshold_mem ha haL j hj hjN)]
    rfl
  · intro j hj hjN
    rw [dilate_removed u ha, dilate_remaining l ha,
      hr.joint _ (threshold_mem ha haL j hj hjN)]

private theorem arbitrarily_fine (hL : 0 ≤ L) (T : ℝ) :
    ∃ (a : ℝ) (N : ℕ), 0 < a ∧ a * L = N ∧ T < a := by
  rcases hL.eq_or_lt with h | h
  · exact ⟨max 0 T + 1, 0, by linarith [le_max_left (0 : ℝ) T], by simp [← h],
      by linarith [le_max_right (0 : ℝ) T]⟩
  obtain ⟨n, hn⟩ := exists_nat_gt (max 0 (T * L))
  exact ⟨(n : ℝ) / L, n, div_pos ((le_max_left _ _).trans_lt hn) h,
    div_mul_cancel₀ _ h.ne', (lt_div_iff₀ h).mpr ((le_max_right _ _).trans_lt hn)⟩

variable [DecidableEq A]

private theorem dilated_bound (t : ℝ) (s : A → ℝ)
    (hl : ∀ i, 0 ≤ l i) (hm : ∀ i, m i ∈ Set.Icc 0 L)
    (hu : ∀ i, u i ∈ Set.Icc 0 L) (hr : ContinuousFlag l m u L r B)
    {F : Finset (Finset A)} (hF : F.Nonempty)
    (hactive : ∀ x, x ∈ Set.Ioc 0 L → realRemoved u x ∈ F)
    {a : ℝ} {N : ℕ} (ha : 0 < a) (haL : a * L = N) :
    a * (L * F.inf' hF (charge (Fintype.card I) t s r B) -
      realPaid l m t s u L (realCut l t L)) ≤ allowance (Fintype.card O) s := by
  have hm' := dilate_le ha haL hm
  have hu' := dilate_le ha haL hu
  have hl' : ∀ i, 0 ≤ dilate a l i := fun i => mul_nonneg ha.le (hl i)
  have hs : ∀ j : ℕ, 1 ≤ j → j ≤ N → realRemoved (dilate a u) j ∈ F := by
    intro j hj hjN
    rw [dilate_removed u ha]
    exact hactive _ (threshold_mem ha haL j hj hjN)
  have hg := grid_min_bound t s hl' hm' hu' (hr.onGrid ha haL) hF hs
  let k := cut (grid (dilate a l)) t N
  have hk : (k : ℝ) / a ∈ Set.Icc 0 L := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) ha.le, (div_le_iff₀ ha).mpr ?_⟩
    rw [mul_comm, haL]
    exact Nat.cast_le.mpr (cut_le _ _ _)
  have hopt := mul_le_mul_of_nonneg_left (realPaid_le_cut l m t s u hk) ha.le
  rw [← dilate_paid l m t s u L _ ha.le, mul_div_cancel₀ _ ha.ne', haL] at hopt
  rw [mul_sub, ← mul_assoc, haL]
  exact sub_le_iff_le_add'.mpr (hg.trans
    (add_le_add hopt (rounding_le _ _ (fun i => (hu' i).1))))

/-- There is no residual rounding term when the ranks are identified at
all thresholds. The optimal cut depends only on the input widths and t. -/
theorem real_min_bound (t : ℝ) (s : A → ℝ) (hL : 0 ≤ L)
    (hl : ∀ i, 0 ≤ l i) (hm : ∀ i, m i ∈ Set.Icc 0 L)
    (hu : ∀ i, u i ∈ Set.Icc 0 L) (hr : ContinuousFlag l m u L r B)
    {F : Finset (Finset A)} (hF : F.Nonempty)
    (hactive : ∀ x, x ∈ Set.Ioc 0 L → realRemoved u x ∈ F) :
    L * F.inf' hF (charge (Fintype.card I) t s r B) ≤
      realPaid l m t s u L (realCut l t L) := by
  by_contra! hlt
  have hp := sub_pos.mpr hlt
  obtain ⟨a, N, ha, haL, hgap⟩ := arbitrarily_fine hL (allowance (Fintype.card O) s /
    (L * F.inf' hF (charge (Fintype.card I) t s r B) - realPaid l m t s u L (realCut l t L)))
  exact (not_lt.mpr (dilated_bound t s hl hm hu hr hF hactive ha haL))
    ((div_lt_iff₀ hp).mp hgap)

end Refinement

section Consequences

variable {l : I → ℝ} {m : O → ℝ} {u : A → ℝ} {L : ℝ} {r B : Finset A → ℕ}

theorem ContinuousFlag.proper_of_top (hr : ContinuousFlag l m u L r B)
    (htop : ∃ i, L ≤ m i) (x : ℝ) (hx : x ∈ Set.Ioc 0 L) :
    r (realRemoved u x) < Fintype.card O := by
  obtain ⟨i, hi⟩ := htop
  have hnot : i ∉ realRemoved m x := by
    intro hin
    exact (not_lt.mpr (hx.2.trans hi)) (mem_filter.mp hin).2
  rw [hr.output _ hx, realLost, ← card_univ]
  apply card_lt_card
  exact ⟨subset_univ _, fun h => hnot (h (mem_univ _))⟩

theorem ContinuousFlag.annular_nonempty (hr : ContinuousFlag l m u L r B)
    (hL : 0 < L) (htop : ∃ i, L ≤ m i) :
    (annular (Fintype.card O) r).Nonempty :=
  ⟨realRemoved u L, (mem_annular _ _ _).mpr (hr.proper_of_top htop L ⟨hL, le_rfl⟩)⟩

variable [DecidableEq A]

theorem real_all_bound (t : ℝ) (s : A → ℝ) (hL : 0 ≤ L)
    (hl : ∀ i, 0 ≤ l i) (hm : ∀ i, m i ∈ Set.Icc 0 L)
    (hu : ∀ i, u i ∈ Set.Icc 0 L) (hr : ContinuousFlag l m u L r B) :
    L * (subsets A).inf' (subsets_nonempty A) (charge (Fintype.card I) t s r B) ≤
      realPaid l m t s u L (realCut l t L) :=
  real_min_bound t s hL hl hm hu hr _ (fun _ _ => mem_subsets _)

theorem real_annular_bound (t : ℝ) (s : A → ℝ) (hL : 0 ≤ L)
    (hl : ∀ i, 0 ≤ l i) (hm : ∀ i, m i ∈ Set.Icc 0 L)
    (hu : ∀ i, u i ∈ Set.Icc 0 L) (hr : ContinuousFlag l m u L r B)
    (hF : (annular (Fintype.card O) r).Nonempty)
    (hproper : ∀ x, x ∈ Set.Ioc 0 L → r (realRemoved u x) < Fintype.card O) :
    L * (annular (Fintype.card O) r).inf' hF (charge (Fintype.card I) t s r B) ≤
      realPaid l m t s u L (realCut l t L) :=
  real_min_bound t s hL hl hm hu hr hF
    (fun x hx => (mem_annular _ _ _).mpr (hproper x hx))

theorem real_annular_bound_of_top (t : ℝ) (s : A → ℝ) (hL : 0 < L)
    (hl : ∀ i, 0 ≤ l i) (hm : ∀ i, m i ∈ Set.Icc 0 L)
    (hu : ∀ i, u i ∈ Set.Icc 0 L) (hr : ContinuousFlag l m u L r B)
    (htop : ∃ i, L ≤ m i) :
    L * (annular (Fintype.card O) r).inf' (hr.annular_nonempty hL htop)
      (charge (Fintype.card I) t s r B) ≤ realPaid l m t s u L (realCut l t L) :=
  real_annular_bound t s hL.le hl hm hu hr _ (hr.proper_of_top htop)

end Consequences

end JointRank
