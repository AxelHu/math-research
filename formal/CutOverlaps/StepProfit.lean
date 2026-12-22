import CutOverlaps.StepRows

/-! A lower bound for the information acquired in a fixed block
of letters when two continuations give separated observations. -/

noncomputable section
open MeasureTheory Set
namespace CutOverlaps.Step
open Cells

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]

def profit (O R : Cells Ω) (D : Set Ω) :=
  entropy μ D O (blank Ω) - entropy μ D O R

variable {D T : Set Ω} {O R : Cells Ω}

theorem profit_nonneg (hD : MeasurableSet D) (O R : Cells Ω) :
    0 ≤ profit μ O R D := by
  refine sub_nonneg.mpr (entropy_mono μ hD O ?_)
  intro y
  rw [blank_at]
  exact subset_univ _

theorem profit_sum (hD : MeasurableSet D) (O R : Cells Ω) :
    profit μ O R D = ∑ U ∈ R.parts, divergence μ O (D ∩ U) D := by
  unfold profit divergence entropy
  rw [R.integral_sum μ hD (score_integrable μ _ _ _),
    R.integral_sum μ hD (score_integrable μ D O R),Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun U hu => ?_
  refine setIntegral_congr_fun (hD.inter (R.part_meas hu)) fun y hy => ?_
  simp only [score,pointCost,univ_inter,blank_at,inter_univ,pair,
    R.eq_of_mem hu hy.2,inter_assoc]

theorem child_le (hD : MeasurableSet D) (O : Cells Ω) (hT : T ∈ R.parts)
    (sub : T ⊆ D) : divergence μ O T D ≤ profit μ O R D := by
  rw [profit_sum μ hD]
  have h := Finset.single_le_sum (s := R.parts)
    (f := fun U => divergence μ O (D ∩ U) D)
    (fun U hu => divergence_nonneg μ hD (hD.inter (R.part_meas hu)) inter_subset_left O) hT
  simpa only [inter_eq_right.mpr sub] using h

def reward (κ γ : ℝ) := (κ * (γ^2/32)) / Real.log 2

theorem reward_pos {κ γ : ℝ} (hκ : 0 < κ) (hγ : 0 < γ) : 0 < reward κ γ :=
  div_pos (by positivity) log_two_pos

theorem profit_pair {S : Set Ω} {g : Ω → ℝ} {κ γ : ℝ}
    (hD : MeasurableSet D) (hS : S ∈ R.parts) (hT : T ∈ R.parts)
    (s : S ⊆ D) (t : T ⊆ D)
    (hκ : 0 < κ) (hγ : 0 < γ) (unit : γ ≤ 1)
    (l : κ * μ.real D ≤ μ.real S) (r : κ * μ.real D ≤ μ.real T)
    (known : O.Known g) (bounded : ∀ y, g y ∈ Icc 0 1)
    (diff : γ ≤ mean μ T g - mean μ S g) :
    reward κ γ * μ.real D ≤ profit μ O R D := by
  have scaled {U : Set Ω} (hu : U ∈ R.parts) (sub : U ⊆ D)
      (m : κ * μ.real D ≤ μ.real U)
      {a : ℝ} (range : |a| ≤ 1/2)
      (gap : γ^2/32 ≤ a * (mean μ U g - mean μ D g) - 2*a^2) :
      reward κ γ * μ.real D ≤ profit μ O R D := by
    rcases (show 0 ≤ μ.real D from measureReal_nonneg).eq_or_lt with hv|p
    · rw [← hv,mul_zero]; exact profit_nonneg μ hD O R
    have pos := (mul_pos hκ p).trans_le m
    refine le_trans ?_ (child_le μ hD O hu sub)
    rw [reward,div_mul_eq_mul_div,div_le_iff₀ log_two_pos]
    rw [mul_right_comm κ]
    exact (mul_le_mul m gap (by positivity) pos.le).trans
      (tilt μ hD (R.part_meas hu) sub pos known bounded range)
  by_cases high : γ/2 ≤ mean μ T g - mean μ D g
  · apply scaled hT t r (a := γ/8) (by rw [abs_le]; constructor <;> linarith)
    nlinarith only [mul_le_mul_of_nonneg_left high hγ.le]
  have low : γ/2 ≤ mean μ D g - mean μ S g := by linarith only [high,diff]
  apply scaled hS s l (a := -(γ/8)) (by rw [abs_le]; constructor <;> linarith)
  nlinarith only [mul_le_mul_of_nonneg_left low hγ.le]

end CutOverlaps.Step
