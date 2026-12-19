import PeakFlat.RieszOrthogonality
import PeakFlat.EntropyCellCounting
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic

/-! The paper's finite-grid entropy drop, for actual characters
and any positive low-pass probability that supplies the uniform
occupied-cell mass lower bound. -/
noncomputable section
namespace PeakFlat.FourierCellEntropy
open Real Finset Set MeasureTheory Measure EntropyBarrier EntropyPhase EntropyCellCounting RieszOrthogonality
open scoped ComplexConjugate
variable {V : Type*} [NormedAddCommGroup V]
variable {I X : Type*} [MeasurableSpace X]

def realRiesz {n : ℕ} (ξ : ℕ→V) (χ : V→X→ℂ) (w : Fin n→ℂ) (β : ℝ) (x : X) :=
  ∏ j : Fin n,(1+β*(w j*χ (ξ j) x).re)

omit [MeasurableSpace X] [NormedAddCommGroup V] in
theorem ofReal_realRiesz {n : ℕ} (ξ : ℕ→V) (χ : V→X→ℂ) (w : Fin n→ℂ) (β : ℝ) (x : X) :
    (realRiesz ξ χ w β x:ℂ)=riesz ξ χ w β x := by
  unfold realRiesz riesz
  push_cast
  rfl

theorem realRiesz_integral_one {n : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    (ξ : ℕ→V) (hξ : ∀ k,4*‖ξ k‖≤‖ξ (k+1)‖) (hfirst : 4≤‖ξ 0‖)
    (χ : V→X→ℂ) (hχ : ∀ v,Measurable (χ v)) (hUnit : ∀ v x,‖χ v x‖=1)
    (h₀ : ∀ x,χ 0 x=1) (hAdd : ∀ v v' x,χ (v+v') x=χ v x*χ v' x)
    (hNeg : ∀ v x,χ (-v) x=conj (χ v x))
    (hBand : ∀ v,1≤‖v‖ → (∫ x,χ v x ∂μ)=0) (w : Fin n→ℂ) (β : ℝ) :
    (∫ x,realRiesz ξ χ w β x ∂μ)=1 := by
  have H := riesz_integral_one μ ξ hξ hfirst χ hχ hUnit h₀ hAdd hNeg hBand w β
  simp_rw [←ofReal_realRiesz] at H
  rw [integral_complex_ofReal] at H
  exact_mod_cast H

theorem fourier_grid_entropy_drop {n : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    (ξ : ℕ→V) (hξ : ∀ k,4*‖ξ k‖≤‖ξ (k+1)‖) (hfirst : 4≤‖ξ 0‖)
    (χ : V→X→ℂ) (hχ : ∀ v,Measurable (χ v)) (hUnit : ∀ v x,‖χ v x‖=1)
    (h₀ : ∀ x,χ 0 x=1) (hAdd : ∀ v v' x,χ (v+v') x=χ v x*χ v' x)
    (hNeg : ∀ v x,χ (-v) x=conj (χ v x))
    (hBand : ∀ v,1≤‖v‖ → (∫ x,χ v x ∂μ)=0)
    (B : Finset I) (p : I→ℝ) (cell : I→Set X) (center : I→X)
    (hp : ∀ i∈B,0<p i) (hm : ∑ i∈B,p i=1)
    (hMeas : ∀ i∈B,MeasurableSet (cell i))
    (hDisj : Set.Pairwise (↑B : Set I) (fun i j=>Disjoint (cell i) (cell j)))
    {γ a : ℝ} (hγ : 0≤γ) (hγ' : γ≤1) (ha : 0<a)
    (hMass : ∀ i∈B,a≤μ.real (cell i))
    (hPeak : ∀ j : Fin n,γ/2≤‖∑ i∈B,(p i:ℂ)*χ (ξ j) (center i)‖)
    (D : Fin n→ℝ) (hD : ∀ (j : Fin n) (i : I),i∈B → ∀ x∈cell i,‖χ (ξ j) (center i)-χ (ξ j) x‖≤D j) :
    entropy B p≤ -log a+(γ/2)*(∑ j,D j)-(n:ℝ)*γ^2/16 := by
  obtain ⟨w,hw,hBound⟩ := finite_entropy_fourier_lower B (Finset.univ : Finset (Fin n)) p
    (fun j i=>χ (ξ j) (center i)) hp hm (fun j _ i _=>(hUnit _ _).le)
    hγ hγ' (fun j _=>hPeak j)
  let β := γ/4
  have hβ : 0≤β := by dsimp only [β]; positivity
  have hβ' : β≤1/4 := by dsimp only [β]; linarith only [hγ']
  let F := realRiesz ξ χ w β
  have hMode (j : Fin n) (x : X) : |(w j*χ (ξ j) x).re|≤1 := by
    refine (Complex.abs_re_le_norm _).trans_eq ?_
    rw [norm_mul,hw,hUnit,mul_one]
  have hFactor (j : Fin n) (x : X) : (1/2:ℝ)≤1+β*(w j*χ (ξ j) x).re := by
    have H := mul_le_mul_of_nonneg_left (abs_le.mp (hMode j x)).1 hβ
    linarith only [H,hβ']
  have hF0 (x : X) : 0<F x := Finset.prod_pos
    (fun j _=>(show (0:ℝ)<1/2 by norm_num).trans_le (hFactor j x))
  have hF1 (x : X) : F x≤(2:ℝ)^n := by
    unfold F realRiesz
    have H (j : Fin n) : 1+β*(w j*χ (ξ j) x).re≤2 := by
      have H := mul_le_mul_of_nonneg_left (abs_le.mp (hMode j x)).2 hβ
      linarith only [H,hβ']
    have H' := Finset.prod_le_prod (s:=(Finset.univ : Finset (Fin n)))
      (fun j _=>(show (0:ℝ)≤1/2 by norm_num).trans (hFactor j x)) (fun j _=>H j)
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using H'
  have hFm : Measurable F :=
    Finset.measurable_prod _ (fun j _=>measurable_const.add (measurable_const.mul
      (Complex.continuous_re.measurable.comp (measurable_const.mul (hχ (ξ j))))))
  have hFi : Integrable F μ :=
    Integrable.of_mem_Icc 0 (2^n) hFm.aemeasurable (ae_of_all _ (fun x=>⟨(hF0 x).le,hF1 x⟩))
  have hOsc (i : I) (hi : i∈B) (x : X) (hx : x∈cell i) :
      log (F (center i))-log (F x)≤(γ/2)*(∑ j,D j) := by
    unfold F realRiesz
    rw [log_prod (fun j _=>(show (0:ℝ)<1/2 by norm_num).trans_le (hFactor j (center i)) |>.ne'),
      log_prod (fun j _=>(show (0:ℝ)<1/2 by norm_num).trans_le (hFactor j x) |>.ne'),
      ←Finset.sum_sub_distrib]
    have HH : ∑ j : Fin n,2*β*D j=(γ/2)*(∑ j,D j) := by
      rw [←Finset.mul_sum]
      have E : 2*β=γ/2 := by unfold β; ring
      rw [E]
    rw [←HH]
    apply Finset.sum_le_sum
    intro j _
    have HL := log_difference_bound (by norm_num : (0:ℝ)<1/2) (hFactor j (center i)) (hFactor j x)
    have hR : |(w j*χ (ξ j) (center i)).re-(w j*χ (ξ j) x).re|≤D j := by
      rw [←Complex.sub_re,←mul_sub]
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul,hw,one_mul]
      exact hD j i hi x hx
    have e : 1+β*(w j*χ (ξ j) (center i)).re-(1+β*(w j*χ (ξ j) x).re)=
        β*((w j*χ (ξ j) (center i)).re-(w j*χ (ξ j) x).re) := by ring
    rw [e,abs_mul,abs_of_nonneg hβ] at HL
    have H := mul_le_mul_of_nonneg_left hR hβ
    have H' := le_abs_self
      (log (1+β*(w j*χ (ξ j) (center i)).re)-log (1+β*(w j*χ (ξ j) x).re))
    linarith only [HL,H,H',show β*|(w j*χ (ξ j) (center i)).re-(w j*χ (ξ j) x).re|/(1/2)=
      2*(β*|(w j*χ (ξ j) (center i)).re-(w j*χ (ξ j) x).re|) by ring,
      show 2*β*D j=2*(β*D j) by ring]
  have hM := center_sum_from_positive_test μ B cell center F hMeas hDisj hFi hF0 ha hMass hOsc
  have hIntegral := realRiesz_integral_one μ ξ hξ hfirst χ hχ hUnit h₀ hAdd hNeg hBand w β
  change (∫ x,F x ∂μ)=1 at hIntegral
  rw [hIntegral,mul_one] at hM
  have H := hBound _ hM
  rw [Finset.card_univ,Fintype.card_fin,log_div (exp_pos _).ne' ha.ne',log_exp] at H
  linarith only [H]

#print axioms ofReal_realRiesz
#print axioms realRiesz_integral_one
#print axioms fourier_grid_entropy_drop
end PeakFlat.FourierCellEntropy
