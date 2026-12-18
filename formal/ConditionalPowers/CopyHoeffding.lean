import ConditionalPowers.DyadicEnergy
import ConditionalPowers.Histories
import Mathlib.Probability.Moments.SubGaussian

/-! Finite real copy laws have uniform Hoeffding tails after 1/sqrt(p)
normalization. The weights are the genuine product weights, and the
one-copy distributions need not be identical. -/
noncomputable section
namespace ConditionalPowers.CopyHoeffding
open MeasureTheory ProbabilityTheory DyadicEnergy Set Finset Real
open scoped ENNReal
variable {I J : Type*} [Fintype I] [Fintype J] [MeasurableSpace I] [MeasurableSingletonClass I]

theorem finite_real_integral (p : I→ℝ) (hp : ∀ i,0≤p i) (f : I→ℝ) :
    (∫ x,f x ∂atomic (fun i=>ENNReal.ofReal (p i)) id) = ∑ i,p i*f i := by
  rw [atomic,integral_finset_sum_measure]
  · simp only [id_eq,integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal (hp _)]
    rfl
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem one_copy_mgf (p x : I→ℝ) (hp : ∀ i,0≤p i) (hp1 : ∑ i,p i=1)
    (hx : ∑ i,p i*x i=0) {D t : ℝ} (hD : 0≤D) (hX : ∀ i, |x i|≤D) :
    ∑ i,p i*exp (t*x i) ≤ exp (D^2*t^2/2) := by
  let μ := atomic (fun i=>ENNReal.ofReal (p i)) (id : I→I)
  letI : IsProbabilityMeasure μ := ⟨by
    dsimp only [μ,atomic,id_eq]
    simp only [Measure.finset_sum_apply,Measure.smul_apply,Measure.dirac_apply_of_mem (mem_univ _),
      smul_eq_mul,mul_one,← ENNReal.ofReal_sum_of_nonneg (fun i _=>hp i),hp1,ENNReal.ofReal_one]⟩
  have hCent : (∫ y,x y ∂μ)=0 := (finite_real_integral p hp x).trans hx
  have hBound : ∀ᵐ i ∂μ,x i∈Icc (-D) D :=
    Filter.Eventually.of_forall fun i=>abs_le.mp (hX i)
  have H := (hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    (measurable_of_finite x).aemeasurable hBound hCent).mgf_le t
  have hNorm : (‖D- -D‖₊:ℝ)=2*D := by
    rw [coe_nnnorm,Real.norm_of_nonneg (by linarith)]
    ring
  simp only [mgf,NNReal.coe_pow,NNReal.coe_div,NNReal.coe_ofNat,hNorm] at H
  change (∫ i,exp (t*x i) ∂atomic (fun i=>ENNReal.ofReal (p i)) id)≤_ at H
  rw [finite_real_integral p hp] at H
  exact H.trans_eq (by congr 1; ring)

theorem normalized_hoeffding [DecidableEq J] (p x : J→I→ℝ)
    (hp : ∀ j i,0≤p j i) (hp1 : ∀ j,∑ i,p j i=1) (hx : ∀ j,∑ i,p j i*x j i=0)
    {D t : ℝ} (hD : 0<D) (hX : ∀ j i, |x j i|≤D) (ht : 0≤t)
    (hJ : 0<(Fintype.card J:ℝ)) :
    (∑ w : J→I with t≤(sqrt (Fintype.card J:ℝ))⁻¹*(∑ j,x j (w j)), ∏ j,p j (w j)) ≤
      exp (-t^2/(2*D^2)) := by
  classical
  let N := (Fintype.card J:ℝ)
  have hN : 0<N := hJ
  let Y (w : J→I) := (sqrt N)⁻¹*(∑ j,x j (w j))
  let W (w : J→I) := ∏ j,p j (w j)
  let s := t/D^2
  have hs : 0≤s := by dsimp only [s]; positivity
  have hW (w : J→I) : 0≤W w := Finset.prod_nonneg fun j _=>hp j (w j)
  have hMGF : ∑ w,W w*exp (s*Y w)≤exp (D^2*s^2/2) := by
    calc
      _ = ∏ j,∑ i,p j i*exp ((s*(sqrt N)⁻¹)*x j i) := by
        rw [Fintype.prod_sum]
        apply Finset.sum_congr rfl
        intro w _
        unfold W Y
        rw [Finset.prod_mul_distrib,← Real.exp_sum,← Finset.mul_sum]
        ring
      _ ≤ ∏ _j : J,exp (D^2*(s*(sqrt N)⁻¹)^2/2) := by
        apply Finset.prod_le_prod
        · intro j _
          exact Finset.sum_nonneg fun i _=>mul_nonneg (hp j i) (exp_nonneg _)
        · intro j _
          exact one_copy_mgf (p j) (x j) (hp j) (hp1 j) (hx j) hD.le (hX j)
      _ = _ := by
        rw [Finset.prod_const,Finset.card_univ,← Real.exp_nat_mul]
        congr 1
        rw [mul_pow,inv_pow,Real.sq_sqrt hN.le]
        change N*(D^2*(s^2*N⁻¹) / 2)=_
        field_simp
  have H := ConditionalPowers.filtered_paths W (fun w=>s*Y w) hW
    (univ.filter (fun w=>t≤Y w)) (a:=s*t)
    (fun w hw=>mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hw).2 hs) hMGF
  refine H.trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  unfold s
  field_simp
  ring

end ConditionalPowers.CopyHoeffding
