import CutOverlaps.StepRectangles

/-! The potential uses the mass of a translated box, with no
division by its area. Its expectation at mesh one is minus the
entropy times log 2. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Classical
namespace CutOverlaps.Step.Plane
open Dictionary Cells

variable {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Finite X]
    (μ : Measure X) [IsProbabilityMeasure μ] (x : X → GridPoint)

def potential (d e : ℕ) (z : GridPoint) :=
  smooth d e (fun p => Real.log (mass μ x d e p)) z

omit [MeasurableSingletonClass X] [Finite X] in
theorem potential_nonpos (d e : ℕ) (z : GridPoint) : potential μ x d e z ≤ 0 := by
  unfold potential smooth average
  exact div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos fun _ _ =>
    div_nonpos_of_nonpos_of_nonneg (Finset.sum_nonpos fun _ _ =>
      Real.log_nonpos measureReal_nonneg measureReal_le_one) (by positivity)) (by positivity)

omit [MeasurableSingletonClass X] [Finite X] [IsProbabilityMeasure μ] in
theorem potential_swap (d e : ℕ) (z : GridPoint) :
    potential μ x d e z = potential μ (Prod.swap ∘ x) e d z.swap := by
  unfold potential
  rw [smooth_swap]
  apply congrArg (fun f => smooth e d f z.swap)
  funext p
  have eq : box x d e p.swap = box (Prod.swap ∘ x) e d p := inter_comm _ _
  simp only [Function.comp_apply,mass,eq]

theorem initial :
    (∫ y, potential μ x 1 1 (x y) ∂μ) = -Dictionary.price μ x * Real.log 2 := by
  have eq (z : GridPoint) : box x 1 1 z = {y | x y = z} := by
    ext y
    simp only [box,window,mem_inter_iff,mem_setOf_eq,Nat.cast_one,Prod.ext_iff]
    omega
  rw [Dictionary.price,entropy,setIntegral_univ,← integral_neg,← integral_mul_const]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [potential,smooth,average,Finset.sum_range_one,Nat.cast_zero,add_zero,Nat.cast_one,
    div_one,mass,eq,Prod.mk.eta,score,pointCost,pair_unit,blank_at,univ_inter,probReal_univ,bits,
    Real.log_one,neg_zero,zero_div,sub_zero,neg_div,neg_neg,div_mul_cancel₀ _ log_two_pos.ne']
  rfl

def fraction (d e : ℕ) (z : GridPoint) :=
  mass μ x d e (z.1-d,z.2) / mass μ x (d+d) e z

theorem fraction_mem (d e : ℕ) (z : GridPoint) : fraction μ x d e z ∈ Icc 0 1 := by
  unfold fraction
  rw [mass_add]
  have l : 0 ≤ mass μ x d e z := measureReal_nonneg
  have r : 0 ≤ mass μ x d e (z.1-d,z.2) := measureReal_nonneg
  refine ⟨div_nonneg r (add_nonneg l r),?_⟩
  rcases (add_nonneg l r).eq_or_lt with e|p
  · rw [← e,div_zero]; exact zero_le_one
  exact (div_le_one p).mpr (le_add_of_nonneg_left l)

theorem half {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    Real.log 2 + Real.log a - Real.log (a+b) ≤ 1 - 2*(b/(a+b)) := by
  have p := add_pos_of_pos_of_nonneg ha hb
  rw [← Real.log_mul (by norm_num) ha.ne',← Real.log_div (by positivity) p.ne']
  refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
  field_simp
  ring

theorem unit_step {d e : ℕ} {s t : ℤ} (hz : 0 < mass μ x d e (s,t)) :
    Real.log 2 + Real.log (mass μ x d e (s,t)) -
      (Real.log (mass μ x (d+d) e (s,t)) + Real.log (mass μ x (d+d) e (s+d,t)))/2 ≤
      fraction μ x d e (s+d,t) - fraction μ x d e (s,t) := by
  have a := half hz (show 0 ≤ mass μ x d e (s-d,t) from measureReal_nonneg)
  have hn : 0 ≤ mass μ x d e (s+d,t) := measureReal_nonneg
  have hp := add_pos_of_nonneg_of_pos hn hz
  have b : Real.log 2 + Real.log (mass μ x d e (s,t)) -
      Real.log (mass μ x d e (s+d,t) + mass μ x d e (s,t)) ≤
      2 * (mass μ x d e (s,t) / (mass μ x d e (s+d,t) + mass μ x d e (s,t))) - 1 := by
    rw [← Real.log_mul (by norm_num) hz.ne',← Real.log_div (by positivity) hp.ne',
      ← mul_div_assoc]
    exact Real.log_le_sub_one_of_pos (by positivity)
  unfold fraction
  rw [mass_add μ x d e (s,t), mass_add μ x d e (s+d,t)]
  simp only [add_sub_cancel_right]
  linarith only [a,b]

end CutOverlaps.Step.Plane
