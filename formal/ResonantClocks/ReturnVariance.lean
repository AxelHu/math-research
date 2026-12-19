import Mathlib.Probability.Moments.Variance
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-! Independent return lengths with common finite variance have the
square-root mean absolute error required by the clock synchronization. -/
noncomputable section
namespace ResonantClocks.ReturnVariance

open MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem mean_abs_le_sqrt_variance (F : Ω → ℝ) (hF : MemLp F 2 μ) :
    (∫ x, |F x - μ[F]| ∂μ) ≤ Real.sqrt (variance F μ) := by
  let G := fun x => F x-μ[F]
  have hG : MemLp G 2 μ := hF.sub (memLp_const _)
  have hAbs : MemLp (fun x => |G x|) (ENNReal.ofReal (2:ℝ)) μ := by
    simpa only [Real.norm_eq_abs,ENNReal.ofReal_ofNat] using hG.norm
  have hOne : MemLp (fun _ : Ω => (1:ℝ)) (ENNReal.ofReal (2:ℝ)) μ := memLp_const _
  have hc : Real.HolderConjugate (2:ℝ) 2 := Real.holderConjugate_iff.mpr (by norm_num)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hc
    (Filter.Eventually.of_forall fun x => abs_nonneg (G x))
    (Filter.Eventually.of_forall fun _ => zero_le_one) hAbs hOne
  simp only [mul_one,Real.one_rpow,integral_const,probReal_univ,
    one_smul,← Real.sqrt_eq_rpow,Real.sqrt_one] at h
  rw [variance_eq_integral hF.aemeasurable]
  simpa [G,Real.rpow_two,sq_abs] using h

theorem pairwise_return_variance {m : ℕ} (X : Fin m → Ω → ℝ) (a v : ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ)
    (hInd : Pairwise fun i j => X i ⟂ᵢ[μ] X j)
    (hm : ∀ i, μ[X i]=a) (hv : ∀ i, variance (X i) μ=v) :
    (∫ x, |(∑ i, X i x)-(m:ℝ)*a| ∂μ) ≤ Real.sqrt ((m:ℝ)*v) := by
  let Y : Ω → ℝ := ∑ i, X i
  have hY_eq : Y = (fun x : Ω => ∑ i, X i x) := by
    funext x
    simp only [Y,Finset.sum_apply]
  have hY : MemLp Y 2 μ := by
    rw [hY_eq]
    exact memLp_finset_sum (Finset.univ : Finset (Fin m)) (fun i _ => hX i)
  have hmY : μ[Y]=(m:ℝ)*a := by
    unfold Y
    simp only [Finset.sum_apply]
    rw [integral_finset_sum _ fun i _ => (hX i).integrable (by norm_num)]
    simp [hm, nsmul_eq_mul]
  have hvY : variance Y μ=(m:ℝ)*v := by
    unfold Y
    rw [IndepFun.variance_sum (fun i _ => hX i) (fun i _ j _ hij => hInd hij)]
    simp [hv, nsmul_eq_mul]
  have h := mean_abs_le_sqrt_variance Y hY
  rw [hmY,hvY] at h
  simpa only [Y,Finset.sum_apply] using h


/-- Rounding the mean return length to a deterministic anchor changes
the expected absolute error by at most one. -/
theorem rounded_pairwise_return_error {m : ℕ} (X : Fin m → Ω → ℝ) (a v n : ℝ)
    (hX : ∀ i, MemLp (X i) 2 μ)
    (hInd : Pairwise fun i j => X i ⟂ᵢ[μ] X j)
    (hm : ∀ i, μ[X i]=a) (hv : ∀ i, variance (X i) μ=v)
    (hRound : |(m:ℝ)*a-n|≤1) :
    (∫ x, |(∑ i, X i x)-n| ∂μ) ≤ Real.sqrt ((m:ℝ)*v)+1 := by
  let S (x : Ω) := ∑ i, X i x
  have hS : Integrable S μ := integrable_finset_sum _ fun i _ => (hX i).integrable (by norm_num)
  have hA (b : ℝ) : Integrable (fun x => |S x-b|) μ := by
    simpa only [Real.norm_eq_abs] using (hS.sub (integrable_const b)).norm
  calc
    _ = ∫ x, |S x-n| ∂μ := rfl
    _ ≤ ∫ x, |S x-(m:ℝ)*a|+1 ∂μ :=
      integral_mono (hA n) ((hA _).add (integrable_const _))
        (fun x => (abs_sub_le (S x) ((m:ℝ)*a) n).trans (add_le_add_right hRound _))
    _ = (∫ x, |S x-(m:ℝ)*a| ∂μ)+1 := by
      rw [integral_add (hA _) (integrable_const _),integral_const,probReal_univ,one_smul]
    _ ≤ _ := add_le_add_left (pairwise_return_variance X a v hX hInd hm hv) _

end ResonantClocks.ReturnVariance
