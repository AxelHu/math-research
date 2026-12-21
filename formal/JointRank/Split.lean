import JointRank.Tests

/-!
# Exact splitting of a real flag into two intervals

This lets an annular argument stop short of the final threshold. The
remaining interval pays its own minimum. The gain split is exact even if
the maximizing cut is on a plateau or a vector enters at the breakpoint.
-/

open Finset

noncomputable section

namespace JointRank

variable {I O A : Type*} [Fintype I] [Fintype O] [Fintype A]

def capWidth (w : I → ℝ) (R : ℝ) (i : I) : ℝ := min (w i) R

def tailWidth (w : I → ℝ) (R : ℝ) (i : I) : ℝ := max (w i - R) 0

omit [Fintype I] in
theorem cap_add_tail (w : I → ℝ) (R : ℝ) (i : I) :
    capWidth w R i + tailWidth w R i = w i := by
  unfold capWidth tailWidth
  rcases le_total (w i) R with hi | hi
  · rw [min_eq_left hi, max_eq_right (sub_nonpos.mpr hi), add_zero]
  · rw [min_eq_right hi, max_eq_left (sub_nonneg.mpr hi)]
    ring

omit [Fintype I] in
theorem cap_bounds {w : I → ℝ} {L R : ℝ} (hR : 0 ≤ R)
    (hw : ∀ i, w i ∈ Set.Icc 0 L) (i : I) : capWidth w R i ∈ Set.Icc 0 R :=
  ⟨le_min (hw i).1 hR, min_le_right _ _⟩

omit [Fintype I] in
theorem tail_bounds {w : I → ℝ} {L R : ℝ} (hR : R ≤ L)
    (hw : ∀ i, w i ∈ Set.Icc 0 L) (i : I) :
    tailWidth w R i ∈ Set.Icc 0 (L - R) :=
  ⟨le_max_right _ _, max_le (sub_le_sub_right (hw i).2 R) (sub_nonneg.mpr hR)⟩

theorem cap_removed (w : I → ℝ) {x R : ℝ} (hx : x ≤ R) :
    realRemoved (capWidth w R) x = realRemoved w x := by
  ext i
  simp [realRemoved, capWidth, not_lt.mpr hx]

theorem tail_removed (w : I → ℝ) (R : ℝ) {x : ℝ} (hx : 0 < x) :
    realRemoved (tailWidth w R) x = realRemoved w (R + x) := by
  ext i
  simp only [realRemoved, mem_filter, mem_univ, true_and, tailWidth, max_lt_iff,
    and_iff_left hx, sub_lt_iff_lt_add]
  rw [add_comm]

theorem tail_remaining (w : I → ℝ) (R : ℝ) {x : ℝ} (hx : 0 < x) :
    realRemaining (tailWidth w R) x = realRemaining w (R + x) := by
  unfold realRemaining
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and, tailWidth, le_max_iff, not_le.mpr hx,
    or_false, le_sub_iff_add_le]
  rw [add_comm]

private theorem eq_by_tests {a b L : ℝ} (ha : a ∈ Set.Icc 0 L) (hb : b ∈ Set.Icc 0 L)
    (h : ∀ x, x ∈ Set.Ioc 0 L → (x ≤ a ↔ x ≤ b)) : a = b := by
  apply le_antisymm
  · rcases ha.1.eq_or_lt with he | hp
    · exact he.symm.le.trans hb.1
    · exact (h a ⟨hp, ha.2⟩).mp le_rfl
  · rcases hb.1.eq_or_lt with he | hp
    · exact he.symm.le.trans ha.1
    · exact (h b ⟨hp, hb.2⟩).mpr le_rfl

theorem realCut_prefix (l : I → ℝ) (t : ℝ) {R L : ℝ} (hR : 0 ≤ R) (hRL : R ≤ L) :
    realCut l t R = min (realCut l t L) R := by
  refine eq_by_tests ⟨realCut_nonneg l t R, realCut_le l t hR⟩
    ⟨le_min (realCut_nonneg _ _ _) hR, min_le_right _ _⟩ ?_
  intro x hx
  rw [le_min_iff, and_iff_left hx.2, realCut_spec l t hx.1 hx.2,
    realCut_spec l t hx.1 (hx.2.trans hRL)]

theorem realCut_tail (l : I → ℝ) (t : ℝ) {R L : ℝ} (hR : 0 ≤ R) (hRL : R ≤ L) :
    realCut (tailWidth l R) t (L - R) = max (realCut l t L - R) 0 := by
  have hL := hR.trans hRL
  have hd := sub_nonneg.mpr hRL
  refine eq_by_tests ⟨realCut_nonneg _ _ _, realCut_le _ _ hd⟩
    ⟨le_max_right _ _, max_le (sub_le_sub_right (realCut_le l t hL) _) hd⟩ ?_
  intro x hx
  have hxL : R + x ≤ L := by linarith [hx.2]
  rw [realCut_spec _ _ hx.1 hx.2, realLost, tail_removed _ _ hx.1, le_max_iff,
    or_iff_left (not_le.mpr hx.1), le_sub_iff_add_le, add_comm x R,
    realCut_spec _ _ (hR.trans_lt (lt_add_of_pos_right R hx.1)) hxL]
  rfl

private theorem split_hinge (h w R : ℝ) :
    max (min h R - w) 0 + max (max (h - R) 0 - max (w - R) 0) 0 = max (h - w) 0 := by
  rcases le_total h R with hh | hh
  · rw [min_eq_left hh, max_eq_right (sub_nonpos.mpr hh),
      max_eq_right (sub_nonpos.mpr (le_max_right _ _)), add_zero]
  rw [min_eq_right hh, max_eq_left (sub_nonneg.mpr hh)]
  rcases le_total w R with hw | hw
  · rw [max_eq_left (sub_nonneg.mpr hw), max_eq_right (sub_nonpos.mpr hw), sub_zero,
      max_eq_left (sub_nonneg.mpr hh), max_eq_left (sub_nonneg.mpr (hw.trans hh))]
    ring
  · rw [max_eq_right (sub_nonpos.mpr hw), max_eq_left (sub_nonneg.mpr hw), zero_add,
      sub_sub_sub_cancel_right]

theorem gain_split (l : I → ℝ) (t : ℝ) {R L : ℝ} (hR : 0 ≤ R) (hRL : R ≤ L) :
    (t * realCut l t R - ∑ i, max (realCut l t R - l i) 0) +
      (t * realCut (tailWidth l R) t (L - R) -
        ∑ i, max (realCut (tailWidth l R) t (L - R) - tailWidth l R i) 0) =
      t * realCut l t L - ∑ i, max (realCut l t L - l i) 0 := by
  rw [realCut_prefix l t hR hRL, realCut_tail l t hR hRL, sub_add_sub_comm,
    ← mul_add, ← sum_add_distrib]
  have he : min (realCut l t L) R + max (realCut l t L - R) 0 = realCut l t L :=
    cap_add_tail (fun _ : Unit => realCut l t L) R ()
  rw [he]
  congr 1
  exact sum_congr rfl (fun i _ => split_hinge _ _ _)

theorem paid_split (l : I → ℝ) (m : O → ℝ) (t : ℝ) (s u : A → ℝ)
    {R L : ℝ} (hR : 0 ≤ R) (hRL : R ≤ L) :
    realPaid l (capWidth m R) t s (capWidth u R) R (realCut l t R) +
      realPaid (tailWidth l R) (tailWidth m R) t s (tailWidth u R) (L - R)
        (realCut (tailWidth l R) t (L - R)) =
      realPaid l m t s u L (realCut l t L) := by
  have hm : (∑ i, capWidth m R i) + (∑ i, tailWidth m R i) = ∑ i, m i := by
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => cap_add_tail m R i)
  have hu : (∑ i, s i * capWidth u R i) + (∑ i, s i * tailWidth u R i) =
      ∑ i, s i * u i := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [← mul_add, cap_add_tail]
  unfold realPaid
  linarith [gain_split l t hR hRL]

section SplitFlag

variable {l : I → ℝ} {m : O → ℝ} {u : A → ℝ}
  {L R : ℝ} {r B : Finset A → ℕ}

theorem ContinuousFlag.prefix (hr : ContinuousFlag l m u L r B) (hRL : R ≤ L) :
    ContinuousFlag l (capWidth m R) (capWidth u R) R r B := by
  constructor
  · intro x hx
    rw [cap_removed u hx.2, realLost, cap_removed m hx.2]
    exact hr.output _ ⟨hx.1, hx.2.trans hRL⟩
  · intro x hx
    rw [cap_removed u hx.2]
    exact hr.joint _ ⟨hx.1, hx.2.trans hRL⟩

private theorem translated_mem (hR : 0 ≤ R) {x : ℝ} (hx : x ∈ Set.Ioc 0 (L - R)) :
    R + x ∈ Set.Ioc 0 L :=
  ⟨add_pos_of_nonneg_of_pos hR hx.1, by linarith [hx.2]⟩

theorem ContinuousFlag.tail (hr : ContinuousFlag l m u L r B) (hR : 0 ≤ R) :
    ContinuousFlag (tailWidth l R) (tailWidth m R) (tailWidth u R) (L - R) r B := by
  constructor
  · intro x hx
    rw [tail_removed u R hx.1, realLost, tail_removed m R hx.1]
    exact hr.output _ (translated_mem hR hx)
  · intro x hx
    rw [tail_removed u R hx.1, tail_remaining l R hx.1]
    exact hr.joint _ (translated_mem hR hx)

variable [DecidableEq A]

/-- Two different families can be used on the two intervals. The common
boundary is assigned to the first interval. -/
theorem two_interval_bound (t : ℝ) (s : A → ℝ) (hR : 0 ≤ R) (hRL : R ≤ L)
    (hl : ∀ i, 0 ≤ l i) (hm : ∀ i, m i ∈ Set.Icc 0 L)
    (hu : ∀ i, u i ∈ Set.Icc 0 L) (hr : ContinuousFlag l m u L r B)
    {F G : Finset (Finset A)} (hF : F.Nonempty) (hG : G.Nonempty)
    (hf : ∀ x, x ∈ Set.Ioc 0 R → realRemoved u x ∈ F)
    (hg : ∀ x, x ∈ Set.Ioc R L → realRemoved u x ∈ G) :
    R * F.inf' hF (charge (Fintype.card I) t s r B) +
      (L - R) * G.inf' hG (charge (Fintype.card I) t s r B) ≤
        realPaid l m t s u L (realCut l t L) := by
  rw [← paid_split l m t s u hR hRL]
  apply add_le_add
  · apply real_min_bound t s hR hl (cap_bounds hR hm) (cap_bounds hR hu) (hr.prefix hRL) hF
    intro x hx
    rw [cap_removed u hx.2]
    exact hf _ hx
  · apply real_min_bound t s (sub_nonneg.mpr hRL) (fun i => le_max_right _ _)
      (tail_bounds hRL hm) (tail_bounds hRL hu) (hr.tail hR) hG
    intro x hx
    rw [tail_removed u R hx.1]
    exact hg _ ⟨lt_add_of_pos_right R hx.1, (translated_mem hR hx).2⟩

/-- The annular rank condition is only needed through R. The remaining
length pays the unrestricted rate rather than being discarded. -/
theorem truncated_annular_bound (t : ℝ) (s : A → ℝ) (hR : 0 ≤ R) (hRL : R ≤ L)
    (hl : ∀ i, 0 ≤ l i) (hm : ∀ i, m i ∈ Set.Icc 0 L)
    (hu : ∀ i, u i ∈ Set.Icc 0 L) (hr : ContinuousFlag l m u L r B)
    (hF : (annular (Fintype.card O) r).Nonempty)
    (hproper : ∀ x, x ∈ Set.Ioc 0 R → r (realRemoved u x) < Fintype.card O) :
    R * (annular (Fintype.card O) r).inf' hF (charge (Fintype.card I) t s r B) +
      (L - R) * (subsets A).inf' (subsets_nonempty A) (charge (Fintype.card I) t s r B) ≤
        realPaid l m t s u L (realCut l t L) :=
  two_interval_bound t s hR hRL hl hm hu hr hF _
    (fun x hx => (mem_annular _ _ _).mpr (hproper x hx)) (fun _ _ => mem_subsets _)

end SplitFlag

end JointRank
