import CutOverlaps.QuotientKraft

/-! Apply the two image-measure statements at H₀+1 to the
literal centre tests of the short-word construction. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
variable {A K : Type*} [Fintype K] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

def outliers (u : Axis K) (d : ℕ) (t : ℝ) :=
  Natural.code r norm ⁻¹' centres (Natural.image r norm p) (project u.val) d (diameter K+1) t

theorem enlarged_pos (K : Type*) [Fintype K] : 0 < diameter K+1 := by
  have := extent_nn K
  unfold diameter
  positivity

theorem lower_outliers {D t ε : ℝ} (dim : Ball.Exact (Natural.image r norm p) D)
    (pt : t < D-1 ∨ t ≤ 0) (pos : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ u, p.law.real (outliers p r norm u d t) ≤ ε := by
  rcases pt with less|neg
  · filter_upwards [low_tail p r norm D dim (sub_pos.mpr less) (enlarged_pos K)
      _ pos] with d h u
    have cap := h u
    rw [sub_sub_cancel,image_real p r norm (measurable_centres _ _ (meas_axis u) _ _ _)] at cap
    exact cap
  filter_upwards with d u
  have h := tolerance_anti (mul_nonpos_of_nonpos_of_nonneg neg (Nat.cast_nonneg d))
  rw [show tolerance 0 = 1 by simp [tolerance]] at h
  have eq : outliers p r norm u d t = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun x hx => ?_
    exact not_lt.mpr (((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans h) hx
  rw [eq,measureReal_empty]
  exact pos.le

theorem upper_outliers (hp : p.Positive) {D : ℝ}
    (dim : Ball.Exact (Natural.image r norm p) D)
    (gap : imageGap (Natural.image r norm p) s D) :
    ∃ T q : ℝ, D-1 < T ∧ 0 < q ∧
    ∀ᶠ d : ℕ in atTop, ∀ u, q ≤ p.law.real (outliers p r norm u d T)ᶜ := by
  obtain ⟨γ,q,pos,pq,high⟩ := high_mass_bound p r norm hp dim (gap.toGap p r norm)
  refine ⟨D-1+γ,q,lt_add_of_pos_right _ pos,pq,?_⟩
  filter_upwards [high _ (enlarged_pos K)] with d h u
  have earn := h u
  rw [image_real p r norm (measurableSet_le
    (measurable_mass _ _ (meas_axis u) _ _) measurable_const)] at earn
  refine earn.trans (measureReal_mono ?_)
  intro x hx
  change massAt (Natural.image r norm p) (project u.val) d (diameter K+1)
      (Natural.code r norm x) ≤ tolerance ((D-1+γ)*d) at hx
  exact not_lt.mpr hx

variable {a d : ℕ} {t T γ B : ℝ}
theorem centred_tails {ε q : ℝ} (ng : 0 ≤ γ) (gap : γ < B)
    (scale : γ*a ≤ t*d) (more : B*a ≤ T*d)
    (timely : p.law.real (late s a d) ≤ min (ε/2) (q/2))
    (low : ∀ u, p.law.real (outliers p r norm u d t) ≤ ε/2)
    (high : ∀ u, q ≤ p.law.real (outliers p r norm u d T)ᶜ) :
    twoTails p γ B (q/2) ε (credit (a := a) p r norm d γ B) := by
  refine ⟨fun u w => (centred_credit_bound p r norm d ng gap.le u w).1,fun u => ?_,fun u => ?_⟩
  · have inc : prefixEvent (below (credit (a := a) p r norm d γ B) γ u) ⊆
        late s a d ∪ outliers p r norm u d t := by
      intro x hx
      by_contra h
      obtain ⟨time,light⟩ := not_or.mp h
      have k := earns p r norm u time scale light
      change credit p r norm d γ B u (block 0 a x) < γ*a at hx
      unfold credit at hx
      rw [if_pos k] at hx
      split at hx
      · exact not_lt.mpr (mul_le_mul_of_nonneg_right gap.le (Nat.cast_nonneg a)) hx
      exact lt_irrefl _ hx
    exact (measureReal_mono inc).trans ((measureReal_union_le _ _).trans
      ((add_le_add (timely.trans (min_le_left _ _)) (low u)).trans_eq (add_halves ε)))
  have inc : (outliers p r norm u d T)ᶜ ⊆ late s a d ∪
      prefixEvent (above (credit (a := a) p r norm d γ B) B u) := by
    intro x hx
    by_cases h : x ∈ late s a d
    · exact Or.inl h
    right
    change B*a ≤ credit p r norm d γ B u (block 0 a x)
    rw [credit,if_pos (earns p r norm u h more hx)]
  have e := (high u).trans ((measureReal_mono inc).trans (measureReal_union_le _ _))
  linarith only [e,timely.trans (min_le_right _ _)]

end CutOverlaps.Dictionary.Past.Quotient
