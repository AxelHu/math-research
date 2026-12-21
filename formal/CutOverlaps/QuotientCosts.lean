import CutOverlaps.QuotientCriterion

/-! Work with entropy of the restricted measure, without dividing
by the event mass. This handles null atoms and empty intersections.
A pointwise small atom gives the lower bound, while the Gibbs
tangent turns a sum of weights into an upper bound. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
open Cells Finset
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {G : Set Ω} (mg : MeasurableSet G)

def cost (G : Set Ω) (P : Cells Ω) := ∫ x in G, pointCost μ G P x ∂μ

theorem cost_pair (G : Set Ω) (P Q : Cells Ω) :
    cost μ G (P.pair Q) = cost μ G P + entropy μ G Q P := by
  unfold cost entropy score
  rw [integral_sub (Cells.cost_integrable μ _ _).integrableOn (Cells.cost_integrable μ _ _).integrableOn]
  ring

omit [IsProbabilityMeasure μ] in
theorem cost_same (G : Set Ω) {P Q : Cells Ω}
    (eq : ∀ x, P.atPoint x = Q.atPoint x) : cost μ G P = cost μ G Q := by
  unfold cost pointCost
  simp only [eq]

include mg

theorem cost_sum (P : Cells Ω) :
    cost μ G P = ∑ U ∈ P.parts, μ.real (G ∩ U) * bits (μ.real (G ∩ U)) := by
  rw [cost,P.integral_sum μ mg (Cells.cost_integrable μ G P)]
  refine sum_congr rfl fun U hu => ?_
  have e : Set.EqOn (pointCost μ G P) (fun _ => bits (μ.real (G ∩ U))) (G ∩ U) :=
    fun _ hx => by rw [pointCost,P.eq_of_mem hu hx.2]
  rw [setIntegral_congr_fun (mg.inter (P.part_meas hu)) e,setIntegral_const,smul_eq_mul]

theorem cost_lower (P : Cells Ω) (t : ℝ)
    (small : ∀ x ∈ G, μ.real (G ∩ P.atPoint x) ≤ tolerance t) :
    μ.real G * t ≤ cost μ G P := by
  rw [cost_sum μ mg P,←P.mass_sum μ mg,sum_mul]
  refine sum_le_sum fun U hU => ?_
  rcases (G ∩ U).eq_empty_or_nonempty with z|⟨x,hx,hu⟩
  · simp [z]
  have q := small x hx
  rw [P.eq_of_mem hU hu] at q
  rcases (measureReal_nonneg (μ := μ) (s := G ∩ U)).eq_or_lt with z|pos
  · simp [←z]
  have h := (Ball.order pos (tolerance_pos _)).mpr q
  rw [Angles.bits_tolerance] at h
  exact mul_le_mul_of_nonneg_left h pos.le

def active (G : Set Ω) (P : Cells Ω) := P.parts.filter fun U => (G ∩ U).Nonempty

theorem cost_upper (P : Cells Ω) (t C : ℝ)
    (capacity : (active G P).card * tolerance t ≤ C) :
    cost μ G P ≤ μ.real G * t + C / Real.log 2 := by
  rw [cost_sum μ mg P,←P.mass_sum μ mg,sum_mul]
  let f (U) := if (G ∩ U).Nonempty then tolerance t else 0
  have h : ∑ U ∈ P.parts, f U ≤ C := by
    simp only [f,←sum_filter,sum_const,nsmul_eq_mul]
    exact capacity
  refine le_trans ?_ (add_le_add le_rfl (div_le_div_of_nonneg_right h log_two_pos.le))
  rw [sum_div,←sum_add_distrib]
  refine sum_le_sum fun U _ => ?_
  rcases (G ∩ U).eq_empty_or_nonempty with z|live
  · simp [z,f]
  have q := tangent (a := μ.real (G ∩ U)) measureReal_nonneg
    ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ) (tolerance_pos t)
  rw [Angles.bits_tolerance] at q
  unfold f
  rw [if_pos live]
  exact q.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (sub_le_self _ measureReal_nonneg) log_two_pos.le))

end CutOverlaps.Dictionary.Past.Quotient
