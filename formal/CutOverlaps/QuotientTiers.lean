import CutOverlaps.QuotientDepths

/-! A typical clock and a light projected ball certify the actual
short-word rebate. All estimates are for one direction at a time. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
variable {A K : Type*} [Fintype K] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

variable {a d : ℕ} {t T γ B : ℝ}

omit [Fintype A] [Nonempty A] [MeasurableSingletonClass A] in
theorem no_heavy (u : Axis K) (k : ℕ) (le : t ≤ 0) :
    heavy p r norm u k t = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
  have h := tolerance_anti (mul_nonpos_of_nonpos_of_nonneg le (Nat.cast_nonneg k))
  rw [show tolerance 0 = 1 by simp [tolerance]] at h
  exact not_lt.mpr (((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans h) hx

omit [Fintype A] [MeasurableSingletonClass A] in
theorem qualifies (u : Axis K) {x : Path A} (time : x ∉ late s a d)
    (light : x ∉ heavy p r norm u d t) (scale : γ*a ≤ t*d) :
    qualified p r norm u d (γ*a) (block 0 a x) := by
  refine ⟨?_,x,rfl,le_trans (not_lt.mp light) (tolerance_anti scale)⟩
  unfold Natural.L
  rw [multiply_depends s _ (read_extend _)]
  exact not_lt.mp time

omit [Fintype A] [MeasurableSingletonClass A] in
theorem tails {ε q : ℝ} (ng : 0 ≤ γ) (gap : γ < B)
    (scale : γ*a ≤ t*d) (more : B*a ≤ T*d)
    (timely : p.law.real (late s a d) ≤ min (ε/2) (q/2))
    (low : ∀ u, p.law.real (heavy p r norm u d t) ≤ ε/2)
    (high : ∀ u, q ≤ p.law.real (heavy p r norm u d T)ᶜ) :
    twoTails p γ B (q/2) ε (rebate (a := a) p r norm d γ B) := by
  have hB := ng.trans_lt gap
  refine ⟨fun v y => ?_,fun u => ?_,fun u => ?_⟩
  · unfold rebate
    split
    · positivity
    split <;> positivity
  · have inc : prefixEvent (below (rebate (a := a) p r norm d γ B) γ u) ⊆
        late s a d ∪ heavy p r norm u d t := by
      intro x hx
      by_contra h
      obtain ⟨time,light⟩ := not_or.mp h
      have k := qualifies p r norm u time light scale
      change rebate p r norm d γ B u (block 0 a x) < γ*a at hx
      unfold rebate at hx
      rw [if_pos k] at hx
      split at hx
      · exact not_lt.mpr (mul_le_mul_of_nonneg_right gap.le (Nat.cast_nonneg a)) hx
      exact lt_irrefl _ hx
    exact (measureReal_mono inc).trans ((measureReal_union_le _ _).trans
      ((add_le_add (timely.trans (min_le_left _ _)) (low u)).trans_eq (add_halves ε)))
  have inc : (heavy p r norm u d T)ᶜ ⊆ late s a d ∪
      prefixEvent (above (rebate (a := a) p r norm d γ B) B u) := by
    intro x hx
    by_cases h : x ∈ late s a d
    · exact Or.inl h
    right
    change B*a ≤ rebate p r norm d γ B u (block 0 a x)
    rw [rebate,if_pos (qualifies p r norm u h hx more)]
  have e := (high u).trans ((measureReal_mono inc).trans (measureReal_union_le _ _))
  linarith only [e,timely.trans (min_le_right _ _)]

end CutOverlaps.Dictionary.Past.Quotient
