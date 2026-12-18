import PeakFlat.EntropyPhase
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic

/-! Passing from a normalized Riesz test to a genuine cell-count
bound, keeping the over-cell logarithmic oscillation explicit. -/
noncomputable section
namespace PeakFlat.EntropyCellCounting
open Real Finset Set MeasureTheory Measure
open EntropyBarrier EntropyPhase

theorem log_difference_bound {x y a : ℝ} (ha : 0<a) (hx : a≤x) (hy : a≤y) :
    |log x-log y|≤|x-y|/a := by
  have hx' := ha.trans_le hx
  have hy' := ha.trans_le hy
  have H (u v : ℝ) (hu : a≤u) (hv : a≤v) (h : v≤u) : log u-log v≤(u-v)/a := by
    have hu' := ha.trans_le hu
    have hv' := ha.trans_le hv
    rw [←log_div hu'.ne' hv'.ne']
    refine (log_le_sub_one_of_pos (div_pos hu' hv')).trans ?_
    rw [show u/v-1=(u-v)/v by field_simp]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr h) ha hv
  rcases le_total y x with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (log_le_log hy' h)),abs_of_nonneg (sub_nonneg.mpr h)]
    exact H x y hx hy h
  · rw [abs_of_nonpos (sub_nonpos.mpr (log_le_log hx' h)),abs_of_nonpos (sub_nonpos.mpr h),
      neg_sub,neg_sub]
    exact H y x hy hx h

variable {J X : Type*} [PseudoMetricSpace X]

theorem log_barrier_oscillation (L : Finset J) (ψ : J→X→ℝ) (b : J→ℝ)
    (hu : ∀ j∈L,∀ x,|ψ j x|≤1)
    (hLip : ∀ j∈L,∀ x y, |ψ j x-ψ j y|≤b j*dist x y)
    {β : ℝ} (hβ : 0≤β) (hβ' : β≤1/2) (x y : X) :
    |log (∏ j∈L,(1+β*ψ j x))-log (∏ j∈L,(1+β*ψ j y))|≤
      2*β*(∑ j∈L,b j)*dist x y := by
  have hpos (i : J) (hi : i∈L) (s : X) : (1/2:ℝ)≤1+β*ψ i s := by
    have H := mul_le_mul_of_nonneg_left (abs_le.mp (hu i hi s)).1 hβ
    linarith only [hβ',H]
  rw [log_prod (fun i hi=>(lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (hpos i hi x)).ne'),
    log_prod (fun i hi=>(lt_of_lt_of_le (by norm_num : (0:ℝ)<1/2) (hpos i hi y)).ne'),
    ←Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ j∈L,2*β*b j*dist x y := by
      apply Finset.sum_le_sum
      intro j hj
      have H := log_difference_bound (by norm_num : (0:ℝ)<1/2) (hpos j hj x) (hpos j hj y)
      rw [show 1+β*ψ j x-(1+β*ψ j y)=β*(ψ j x-ψ j y) by ring,
        abs_mul,abs_of_nonneg hβ] at H
      refine H.trans ?_
      have h := mul_le_mul_of_nonneg_left (hLip j hj x y) hβ
      linarith only [h,show (β*|ψ j x-ψ j y|)/(1/2)=2*(β*|ψ j x-ψ j y|) by ring,
        show 2*β*b j*dist x y=2*(β*(b j*dist x y)) by ring]
    _ = _ := by simp only [←Finset.mul_sum,←Finset.sum_mul]

section Cells
variable {I Ω : Type*} [MeasurableSpace Ω]

theorem center_sum_from_positive_test (μ : Measure Ω) [IsFiniteMeasure μ]
    (B : Finset I) (cell : I→Set Ω) (center : I→Ω) (F : Ω→ℝ)
    (hMeas : ∀ i∈B,MeasurableSet (cell i))
    (hDisj : Set.Pairwise (↑B : Set I) (fun i j=>Disjoint (cell i) (cell j)))
    (hI : Integrable F μ) (hPos : ∀ x,0<F x)
    {a D : ℝ} (ha : 0<a)
    (hMass : ∀ i∈B,a≤μ.real (cell i))
    (hOsc : ∀ i∈B,∀ x∈cell i,log (F (center i))-log (F x)≤D) :
    (∑ i∈B,F (center i))≤(exp D/a)*(∫ x,F x ∂μ) := by
  have hLower (i : I) (hi : i∈B) :
      (exp (-D)*a)*F (center i)≤∫ x in cell i,F x ∂μ := by
    have hP (x : Ω) (hx : x∈cell i) : exp (-D)*F (center i)≤F x := by
      have H : -D+log (F (center i))≤log (F x) := by linarith only [hOsc i hi x hx]
      have HH := exp_le_exp.mpr H
      rwa [exp_add,exp_log (hPos (center i)),exp_log (hPos x)] at HH
    have H : (∫ x in cell i,(exp (-D)*F (center i)) ∂μ)≤∫ x in cell i,F x ∂μ :=
      setIntegral_mono_on (integrable_const _) hI.integrableOn (hMeas i hi) hP
    rw [setIntegral_const,smul_eq_mul] at H
    have H₀ := mul_le_mul_of_nonneg_right (hMass i hi)
      (mul_nonneg (exp_pos (-D)).le (hPos (center i)).le)
    exact (show (exp (-D)*a)*F (center i)≤μ.real (cell i)*(exp (-D)*F (center i)) by
      linarith only [H₀,show (exp (-D)*a)*F (center i)=a*(exp (-D)*F (center i)) by ring]).trans H
  have hSum := Finset.sum_le_sum hLower
  rw [←Finset.mul_sum,←integral_biUnion_finset B hMeas hDisj (fun _ _=>hI.integrableOn)] at hSum
  have hI' := setIntegral_le_integral (s:=⋃ i∈B,cell i) hI (ae_of_all _ (fun x=>(hPos x).le))
  have HH := hSum.trans hI'
  have Hpos : 0<exp (-D)*a := mul_pos (exp_pos _) ha
  have H : (∑ i∈B,F (center i))≤(∫ x,F x ∂μ)/(exp (-D)*a) :=
    (le_div_iff₀ Hpos).mpr (by rw [mul_comm]; exact HH)
  refine H.trans_eq ?_
  rw [exp_neg]
  field_simp [(exp_pos D).ne',ha.ne']

end Cells

#print axioms log_difference_bound
#print axioms log_barrier_oscillation
#print axioms center_sum_from_positive_test
end PeakFlat.EntropyCellCounting
