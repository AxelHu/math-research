import ConditionalPowers.OriginalReturnSurprise
import ConditionalPowers.GridJump

/-! At grid time s the mass of a ball of radius exp(-s) is charged
to neighbouring cells of its centre. Every probability is charged at
most 5^d times. The total charge of the uniform floor is bounded too. -/

noncomputable section
open Set Real MeasureTheory Metric
open scoped Classical
namespace ConditionalPowers.OriginalReturnInformation
open EntropyObservations EntropyLower BlockGridGeometry GridJump MeasureLabelEntropy

variable {J : Type} [Fintype J] [DecidableEq J]

theorem grid_card (L : ℕ) : Fintype.card (Grid L) ≤ 2*L+1 := by
  let f : Grid L → ↥(Finset.Icc (-(L : ℤ)) L) :=
    fun a => ⟨a.val,Finset.mem_Icc.mpr a.property⟩
  have hinj : Function.Injective f := fun _ _ e =>
    Subtype.ext (congrArg (fun a : ↥(Finset.Icc (-(L : ℤ)) L) => a.val) e)
  apply (Fintype.card_le_of_injective f hinj).trans
  rw [Fintype.card_coe,Int.card_Icc]
  omega

theorem floor_budget (J : Type) [Fintype J] [DecidableEq J]
    {R t : ℝ} (hr : 0 ≤ R) (ht : 0 ≤ t) :
    (Fintype.card (J → Grid (cap R t)) : ℝ) * exp (-(Fintype.card J * t)) ≤
      (2*R+3)^Fintype.card J := by
  rw [Fintype.card_fun,Nat.cast_pow,exp_neg,←div_eq_mul_inv,div_le_iff₀ (exp_pos _),
    exp_nat_mul,←mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have card : (Fintype.card (Grid (cap R t)) : ℝ) ≤ 2*(cap R t : ℝ)+1 := by
    exact_mod_cast grid_card (cap R t)
  have ceiling : (cap R t : ℝ) < exp t * R + 1 := Nat.ceil_lt_add_one (by positivity)
  linarith [one_le_exp_iff.mpr ht]

def reading (R t : ℝ) (y : J → ℝ) := observe (cap R t) (exp t • y)

omit [Fintype J] [DecidableEq J] in
theorem reading_measurable (R t : ℝ) : Measurable (reading (J := J) R t) :=
  (observe_measurable _).comp (measurable_id.const_smul (exp t))

def neighbours {L : ℕ} (i : J → Grid L) := window L (corner i) 2

def nearby (μ : Measure (J → ℝ)) (R t : ℝ) :=
  charge (labelProbability μ (reading R t)) neighbours

theorem nearby_nonneg (μ : Measure (J → ℝ)) (R t : ℝ) (i : J → Grid (cap R t)) :
    0 ≤ nearby μ R t i := by
  apply Finset.sum_nonneg
  intro j _
  split
  · exact measureReal_nonneg
  · exact le_rfl

theorem nearby_total (μ : Measure (J → ℝ)) [IsProbabilityMeasure μ] (R t : ℝ) :
    ∑ i, nearby μ R t i ≤ (5 : ℝ)^Fintype.card J := by
  apply charge_total _ (fun _ => measureReal_nonneg)
    (label_total μ _ (reading_measurable R t))
  intro i
  have h := window_card (cap R t) (corner i) 2
  norm_num at h
  exact_mod_cast h

theorem reading_near {R t : ℝ} {x y : J → ℝ} (hy : ‖y‖ ≤ R)
    (h : dist y x < exp (-t)) : reading R t x ∈ neighbours (reading R t y) := by
  apply observe_mem_window
  apply (norm_sub_le_norm_sub_add_norm_sub _ (exp t • y) _).trans
  have he : ‖exp t • x - exp t • y‖ ≤ 1 := by
    rw [←smul_sub,norm_smul,Real.norm_of_nonneg (exp_pos _).le,←dist_eq_norm,dist_comm]
    exact (mul_le_mul_of_nonneg_left h.le (exp_pos _).le).trans_eq
      (by rw [←exp_add,add_neg_cancel,exp_zero])
  exact (add_le_add he (corner_close _ _ (coord hy t))).trans (by norm_num)

theorem ball_charge (μ : Measure (J → ℝ)) [IsProbabilityMeasure μ] {R : ℝ}
    (support : ∀ᵐ y ∂μ, ‖y‖ ≤ R) (t : ℝ) (x : J → ℝ) :
    μ.real (ball x (exp (-t))) ≤ nearby μ R t (reading R t x) := by
  let B := ball x (exp (-t))
  let T := {y : J → ℝ | ‖y‖ ≤ R}
  have hm : MeasurableSet (B ∩ T) :=
    measurableSet_ball.inter (measurableSet_le measurable_norm measurable_const)
  have eq : μ.real B = μ.real (B ∩ T) := by
    unfold Measure.real
    have ht : ∀ᵐ y ∂μ, y ∈ T := support
    rw [Set.inter_comm B T,Measure.measure_inter_eq_of_ae ht]
  rw [eq,←sum_measured_fibers μ _ (reading_measurable R t) _ hm,nearby,charge]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : reading R t x ∈ neighbours i
  · rw [if_pos hi]
    exact measureReal_mono inter_subset_right (measure_ne_top _ _)
  have empty : (B ∩ T) ∩ (reading R t ⁻¹' {i}) = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro y ⟨⟨hy,hyt⟩,he⟩
    change reading R t y = i at he
    exact hi (he ▸ reading_near hyt hy)
  rw [empty,measureReal_empty,if_neg hi]

end ConditionalPowers.OriginalReturnInformation
