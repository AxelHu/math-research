import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Uniform

/-! Actual Fourier integrals of finite independent sparse fair-coin
translations. Arbitrarily selected factors bound the magnitude above,
as required before the Erdős–Kahane counting argument. -/
noncomputable section
namespace MultiplicativeConvolutions.FairCoinFourier
open Set MeasureTheory MeasureTheory.Measure ProbabilityTheory Finset
open scoped ENNReal

def phase (t : ℝ) : ℂ := Complex.exp (↑(2*Real.pi*t) * Complex.I)

theorem phase_sum {I : Type*} [Fintype I] (w : I→ℝ) :
    phase (∑ i,w i)=∏ i,phase (w i) := by
  simp only [phase,Finset.mul_sum,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]

theorem phase_norm (t : ℝ) : ‖phase t‖=1 := Complex.norm_exp_ofReal_mul_I _

theorem phase_zero : phase 0=1 := by simp [phase]

theorem phase_half_norm (t : ℝ) :
    ‖((1:ℂ)+phase t)/2‖=|Real.cos (Real.pi*t)| := by
  let z : ℂ := (Real.pi*t:ℝ)
  have E : phase t=Complex.exp ((z*Complex.I)+(z*Complex.I)) := by
    unfold phase
    congr 1
    norm_num [z]
    ring
  have hF : ((1:ℂ)+phase t)/2=Complex.exp (z*Complex.I)*Complex.cos z := by
    unfold Complex.cos
    rw [E,←mul_div_assoc,mul_add,←Complex.exp_add,←Complex.exp_add]
    have hz : z*Complex.I+(-z)*Complex.I=0 := by ring
    rw [hz,Complex.exp_zero,add_comm]
  rw [hF,norm_mul,Complex.norm_exp_ofReal_mul_I,one_mul,←Complex.ofReal_cos,Complex.norm_real,
    Real.norm_eq_abs]

abbrev fair : Measure (Fin 2) := (PMF.uniformOfFintype (Fin 2)).toMeasure

theorem fair_atom (j : Fin 2) : fair.real {j}=1/2 := by
  rw [measureReal_def,fair,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
  norm_num [PMF.uniformOfFintype_apply]

def coin (x : ℝ) (j : Fin 2) : ℝ := if j=0 then 0 else x

theorem fair_integral_phase (t : ℝ) :
    (∫ j : Fin 2,phase (coin t j) ∂fair)=((1:ℂ)+phase t)/2 := by
  have hM : Measurable (fun j : Fin 2=>phase (coin t j)) := measurable_of_countable _
  have hInt : Integrable (fun j : Fin 2=>phase (coin t j)) fair :=
    Integrable.of_bound hM.aestronglyMeasurable 1 (ae_of_all _ fun j=>by rw [phase_norm])
  rw [integral_fintype hInt,Fin.sum_univ_two]
  have h0 : coin t 0=0 := by simp [coin]
  have h1 : coin t 1=t := by simp [coin]
  simp only [fair_atom,h0,h1,phase_zero]
  change ((↑(1/2:ℝ):ℂ)*1)+((↑(1/2:ℝ):ℂ)*phase t)=_
  push_cast
  ring

variable {I : Type*} [Fintype I]

def finiteFourier (w : I→ℝ) (ξ : ℝ) : ℂ :=
    ∫ x : I→Fin 2,phase (ξ*(∑ i,coin (w i) (x i))) ∂(Measure.pi (fun _=>fair))

theorem finiteFourier_norm (w : I→ℝ) (ξ : ℝ) :
    ‖finiteFourier w ξ‖=∏ i,|Real.cos (Real.pi*(ξ*w i))| := by
  have E (x : I→Fin 2) : phase (ξ*(∑ i,coin (w i) (x i)))=
      ∏ i,phase (coin (ξ*w i) (x i)) := by
    rw [Finset.mul_sum,phase_sum]
    exact Finset.prod_congr rfl fun i _=>by congr 1; by_cases h : x i=0 <;> simp [coin,h]
  unfold finiteFourier
  simp_rw [E]
  have HF := integral_fintype_prod_eq_prod (μ:=fun _ : I=>fair) (fun i x=>phase (coin (ξ*w i) x))
  calc
    _ = ‖∏ i, ∫ x, phase (coin (ξ*w i) x) ∂fair‖ := congrArg norm HF
    _ = _ := by
      rw [norm_prod]
      exact Finset.prod_congr rfl fun i _=>by rw [fair_integral_phase,phase_half_norm]

theorem selected_cosine_factors (w : I→ℝ) (ξ : ℝ) (J : Finset I) :
    ‖finiteFourier w ξ‖ ≤ ∏ i∈J,|Real.cos (Real.pi*(ξ*w i))| := by
  classical
  rw [finiteFourier_norm]
  exact Finset.prod_le_prod_of_subset_of_le_one (Finset.subset_univ J)
    (fun i _=>abs_nonneg _) (fun i _ _=>Real.abs_cos_le_one _)

end MultiplicativeConvolutions.FairCoinFourier
