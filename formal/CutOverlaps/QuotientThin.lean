import CutOverlaps.QuotientScalar

/-! A convenient form of exact dimensionality. A single typical
set controls every subset of diameter at most a fixed multiple of
the mesh. The subset itself need not be measurable. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
open Cells Topology
variable {Ω K : Type*} [Fintype K] [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → Space K)

def thin (G : Set Ω) (k : ℕ) (C a : ℝ) :=
  ∀ S : Set Ω, S ⊆ G →
    (∀ x ∈ S, ∀ y ∈ S, dist (X y) (X x) ≤ C * period k) →
      μ.real S ≤ tolerance (a*k)

def diffuse (a : ℝ) :=
  ∀ C : ℝ, 0 < C → ∀ η : ℝ, 0 < η → ∀ᶠ k : ℕ in atTop,
    ∃ G : Set Ω, MeasurableSet G ∧ μ.real Gᶜ ≤ η ∧ thin μ X G k C a

theorem exact_diffuse (mx : Measurable X) {D a : ℝ} (exactDim : Ball.Exact (μ.map X) D)
    (below : a < D) : diffuse μ X a := by
  intro C pc η pe
  let h (k : ℕ) := (C+1)*period k
  let O (k : ℕ) := {x | tolerance (a*k) < localMass μ X (h k) x}
  have mo (k) : MeasurableSet (O k) :=
    measurableSet_lt measurable_const (local_meas μ X mx _)
  have avoid : ∀ᵐ x ∂μ, ∀ᶠ k : ℕ in atTop, x ∉ O k := by
    filter_upwards [radius_info μ X mx exactDim (show 0 < C+1 by positivity)] with x lim
    filter_upwards [lim.eventually_const_lt below,eventually_gt_atTop 0] with k cost pk
    have e := (lt_div_iff₀ (show 0 < (k:ℝ) by exact_mod_cast pk)).mp cost
    change ¬ tolerance (a*k) < localMass μ X (h k) x
    rw [local_map μ X mx]
    refine not_lt.mpr ?_
    rcases (measureReal_nonneg (μ := μ.map X)
      (s := Metric.ball (X x) (h k))).eq_or_lt with z|live
    · exact z.ge.trans (tolerance_pos _).le
    apply (Ball.order live (tolerance_pos _)).mp
    rw [Angles.bits_tolerance]
    exact e.le
  filter_upwards [(rare_events μ mo avoid).eventually_lt_const pe] with k hk
  refine ⟨(O k)ᶜ,(mo k).compl,by rw [compl_compl]; exact hk.le,?_⟩
  intro S good near
  rcases S.eq_empty_or_nonempty with z|⟨x,hx⟩
  · rw [z,measureReal_empty]
    exact (tolerance_pos _).le
  have cap : localMass μ X (h k) x ≤ tolerance (a*k) := not_lt.mp (good hx)
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans cap
  intro y hy
  exact (near x hx y hy).trans_lt
    (mul_lt_mul_of_pos_right (lt_add_one C) (period_pos k))

theorem thin_cost {G : Set Ω} (mg : MeasurableSet G) {k : ℕ} {C a : ℝ}
    (h : thin μ X G k C a) (P : Cells Ω)
    (near : ∀ x y, y ∈ P.atPoint x → dist (X y) (X x) ≤ C * period k) :
    μ.real G * (a*k) ≤ cost μ G P := by
  apply cost_lower μ mg
  intro x _
  exact h _ Set.inter_subset_left (fun y hy z hz =>
    near y z (by rw [P.stable hy.2]; exact hz.2))

theorem small_bound {gap η : ℝ} (pos : 0 < gap) (pe : 0 < η) (C : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ u : ℝ, u*(gap*k) ≤ C → u ≤ η := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (C/(η*gap))),eventually_gt_atTop 0] with k large pk u h
  apply le_of_mul_le_mul_right _ (show 0 < gap*k by positivity)
  have e := (div_le_iff₀ (mul_pos pe pos)).mp large
  linarith only [h,e]

end CutOverlaps.Dictionary.Past.Quotient
