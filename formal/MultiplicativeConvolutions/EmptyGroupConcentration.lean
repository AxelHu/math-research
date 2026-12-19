import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.SpecialFunctions.Exp

/-! Exponential concentration for empty-group markers with independent
but not necessarily identically distributed probabilities. A fixed
upper bound on the empty probability yields a concrete exponential
tail, using the exact product moment and Markov's inequality. -/
noncomputable section
namespace MultiplicativeConvolutions.EmptyGroupConcentration
open Set MeasureTheory MeasureTheory.Measure Finset

def mark (j : Fin 2) : ℝ := if j=0 then 1 else 0

theorem mark_nonneg (j : Fin 2) : 0 ≤ mark j := by unfold mark; split <;> norm_num

theorem mark_le_one (j : Fin 2) : mark j≤1 := by unfold mark; split <;> norm_num

theorem one_marker_moment (ν : Measure (Fin 2)) [IsProbabilityMeasure ν] :
    (∫ j : Fin 2,Real.exp (mark j) ∂ν)=1+ν.real {0}*(Real.exp 1-1) := by
  have hInt : Integrable (fun j : Fin 2=>Real.exp (mark j)) ν :=
    Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (Real.exp 1)
      (ae_of_all _ fun j=>by rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr (mark_le_one _))
  have hMass := integral_fintype (μ:=ν) (integrable_const (1:ℝ))
  rw [Fin.sum_univ_two] at hMass
  simp only [integral_const,probReal_univ,smul_eq_mul,mul_one] at hMass
  rw [integral_fintype hInt,Fin.sum_univ_two]
  have hOne : mark 1=0 := by simp [mark]
  have hZero : mark 0=1 := by simp [mark]
  simp only [hZero,hOne,smul_eq_mul,Real.exp_zero,mul_one]
  linarith only [hMass]

variable {I : Type*} [Fintype I]

def markerCount (x : I→Fin 2) : ℝ := ∑ i,mark (x i)

theorem marker_moment_bound (ν : I→Measure (Fin 2)) [∀ i,IsProbabilityMeasure (ν i)]
    {q : ℝ} (hQ : ∀ i,(ν i).real {0}≤q) :
    (∫ x : I→Fin 2, Real.exp (markerCount x) ∂(Measure.pi ν))≤
      Real.exp ((Fintype.card I:ℝ)*q*(Real.exp 1-1)) := by
  have hF := integral_fintype_prod_eq_prod (μ:=ν) (fun _ j=>Real.exp (mark j))
  have HEq : (∫ x : I→Fin 2,Real.exp (markerCount x) ∂(Measure.pi ν))=
      ∏ i, ∫ j,Real.exp (mark j) ∂(ν i) := by
    simp only [markerCount,Real.exp_sum]
    exact hF
  rw [HEq]
  have hE : 0≤Real.exp 1-1 := sub_nonneg.mpr (by simpa only [Real.exp_zero] using (Real.exp_le_exp.mpr (zero_le_one: (0:ℝ)≤1)))
  calc
    _ ≤ ∏ _ : I,Real.exp (q*(Real.exp 1-1)) := by
      apply Finset.prod_le_prod
      · intro i _
        exact integral_nonneg (fun _=> (Real.exp_pos _).le)
      · intro i _
        rw [one_marker_moment]
        have H : (ν i).real {0}*(Real.exp 1-1)≤q*(Real.exp 1-1) :=
          mul_le_mul_of_nonneg_right (hQ i) hE
        exact (show 1+(ν i).real {0}*(Real.exp 1-1)≤q*(Real.exp 1-1)+1 by linarith only [H]).trans
          (Real.add_one_le_exp _)
    _ = _ := by rw [Finset.prod_const,Finset.card_univ,←Real.exp_nat_mul]; congr 1; ring

theorem empty_group_exponential_bound
    (ν : I→Measure (Fin 2)) [∀ i,IsProbabilityMeasure (ν i)]
    {q κ : ℝ} (hQ : ∀ i,(ν i).real {0}≤q)
    (hqκ : q*(Real.exp 1-1)≤κ/2) :
    (Measure.pi ν).real {x | κ*(Fintype.card I:ℝ)≤markerCount x}≤
      Real.exp (-(κ*(Fintype.card I:ℝ))/2) := by
  let P := Measure.pi ν
  have hN : (∫ x : I→Fin 2,Real.exp (markerCount x) ∂P)≤
      Real.exp ((Fintype.card I:ℝ)*κ/2) :=
    (marker_moment_bound ν hQ).trans (Real.exp_le_exp.mpr (by nlinarith only [hqκ]))
  have hInt : Integrable (fun x : I→Fin 2=>Real.exp (markerCount x)) P := by
    classical
    apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (Real.exp (Fintype.card I))
    apply ae_of_all
    intro x
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
    unfold markerCount
    exact (Finset.sum_le_sum fun j _=>mark_le_one (x j)).trans_eq (by simp)
  have H := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all P (fun x : I→Fin 2=>(Real.exp_pos (markerCount x)).le)) hInt (Real.exp (κ*(Fintype.card I:ℝ)))
  simp only [Real.exp_le_exp] at H
  have h : P.real {x | κ*(Fintype.card I:ℝ)≤markerCount x}≤
      Real.exp ((Fintype.card I:ℝ)*κ/2)/Real.exp (κ*(Fintype.card I:ℝ)) :=
    (le_div_iff₀ (Real.exp_pos _)).mpr (by rw [mul_comm]; exact H.trans hN)
  rw [←Real.exp_sub] at h
  exact h.trans_eq (by congr 1; ring)

end MultiplicativeConvolutions.EmptyGroupConcentration
