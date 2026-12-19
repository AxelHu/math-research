import PeakFlat.BlockExpectation
import PeakFlat.PhaseTestTail

/-! A uniformly small pointwise error between a phase reading and its
local-block reading is a multiplicative error in the positive tests.
The two signs give, respectively, largest-cell growth and a bad-tail
bound. -/
noncomputable section
namespace PeakFlat.BlockTestStability
open Finset
open PeakFlat.PositiveBlockTests PeakFlat.BlockExpectation PeakFlat.FiniteClockPaths

theorem plus_factor_stable {b x y : ℝ} (hb : 0≤b) (_hb₁ : b≤1)
    (hx : |x|≤1) (hy : |y|≤1) (hxy : |x-y|≤b/12) :
    0≤1+x/2 ∧ (1-b/12)*(1+y/2)≤1+x/2 := by
  have hX := (abs_le.mp hx).1
  have hY := (abs_le.mp hy).1
  have hE := (abs_le.mp hxy).1
  have HT := mul_nonneg (show 0≤b/12 by positivity) (show 0≤1/2+y/2 by linarith only [hY])
  constructor
  · linarith only [hX]
  · nlinarith only [HT,hE]

theorem minus_factor_stable {b x y : ℝ} (hb : 0≤b) (hb₁ : b≤1)
    (hx : |x|≤1) (hy : |y|≤1) (hxy : |x-y|≤b/12) :
    0≤1-(b/8)*x ∧ 1-(b/8)*x≤(1+b^2/48)*(1-(b/8)*y) := by
  have hX := (abs_le.mp hx).2
  have hY := (abs_le.mp hy).2
  have hE := (abs_le.mp hxy).1
  have H₀ := mul_le_mul_of_nonneg_left hX (show 0≤b/8 by positivity)
  have H₁ := mul_le_mul_of_nonneg_left hY (show 0≤b/8 by positivity)
  have H₂ := mul_le_mul_of_nonneg_left hE (show 0≤b/8 by positivity)
  have HT := mul_nonneg (show 0≤b^2/48 by positivity) (show 0≤1/2-(b/8)*y from by linarith only [H₁,hb₁])
  constructor
  · linarith only [H₀,hb₁]
  · nlinarith only [HT,H₂]

theorem plus_row_after_error {b : ℝ} (hb : 0≤b) (hb₁ : b≤1) :
    1+b/4≤(1-b/12)*(1+(1/2)*(3*b/4)) := by
  nlinarith only [hb,mul_nonneg hb (sub_nonneg.mpr hb₁)]

theorem minus_row_after_error {b : ℝ} (_hb : 0≤b) (_hb₁ : b≤1) :
    (1+b^2/48)*(1-(b/8)*(3*b/4))≤1-b^2/16 := by
  nlinarith only [sq_nonneg (b^2),sq_nonneg b]

variable {S E : Type*} [Fintype E]

theorem clipped_block_test_expectations (p : S→E→ℝ) (next : S→E→S)
    (hp : ∀ s e,0≤p s e) (hMass : ∀ s,∑ e,p s e=1) (B T : ℕ)
    (Y : ℕ→S→(Fin B→E)→ℝ) (hY : ∀ j s w,|Y j s w|≤1)
    {b : ℝ} (hb : 0≤b) (hb₁ : b≤1)
    (hMean : ∀ j s,3*b/4≤∑ w : Fin B→E,weight p next B s w*Y j s w)
    (t n : ℕ) (s : S) :
    (1+b/4)^n≤
      (∑ w : Fin (horizon B T n)→E,weight p next (horizon B T n) s w*
        blockProduct next B T (fun j u v=>(1-b/12)*(1+Y j u v/2)) t n s w) ∧
    (∑ w : Fin (horizon B T n)→E,weight p next (horizon B T n) s w*
        blockProduct next B T (fun j u v=>(1+b^2/48)*(1-(b/8)*Y j u v)) t n s w)
      ≤(1-b^2/16)^n := by
  let P (_ : ℕ) (x : S) (w : Fin B→E) := weight p next B x w
  let N (_ : ℕ) (x : S) (w : Fin B→E) := pathEnd next B x w
  have hP (j : ℕ) (x : S) (w : Fin B→E) : 0≤P j x w := weight_nonneg p next hp B x w
  have hP₁ (j : ℕ) (x : S) : ∑ w,P j x w=1 := weight_sum_one p next hMass B x
  have hEY (j : ℕ) (x : S) : ∑ w,P j x w*Y j x w≤1 := by
    rw [←hP₁ j x]
    exact Finset.sum_le_sum (fun w _=>by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_le.mp (hY j x w)).2 (hP j x w))
  have hExpand (α β : ℝ) (j : ℕ) (x : S) :
      (∑ w,P j x w*(α*(1+β*Y j x w)))=α*(1+β*∑ w,P j x w*Y j x w) := by
    simp_rw [show ∀ w,P j x w*(α*(1+β*Y j x w))=
      α*(P j x w+β*(P j x w*Y j x w)) from fun w=>by ring]
    rw [←Finset.mul_sum,Finset.sum_add_distrib,hP₁ j x,←Finset.mul_sum]
  have hPlus0 : 0≤1-b/12 := by linarith only [hb₁]
  have hMinus0 : 0≤1+b^2/48 := by positivity
  have hUpper : 0≤1-b^2/16 := by nlinarith only [hb,hb₁,mul_nonneg hb (sub_nonneg.mpr hb₁)]
  rw [summed_blockProduct p next hMass,summed_blockProduct p next hMass]
  constructor
  · have H := testExpectation_bounds P N (fun j u v=>(1-b/12)*(1+Y j u v/2)) hP
      (fun j u v=>mul_nonneg hPlus0 (by linarith only [(abs_le.mp (hY j u v)).1]))
      (a:=1+b/4) (b:=2)
      (fun j u=>by
        simp_rw [show ∀ v : Fin B→E,Y j u v/2=(1/2)*Y j u v from fun _=>by ring]
        rw [hExpand]
        exact (plus_row_after_error hb hb₁).trans
          (mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_left (hMean j u) (by norm_num : (0:ℝ)≤1/2)) 1) hPlus0))
      (fun j u=>by
        simp_rw [show ∀ v : Fin B→E,Y j u v/2=(1/2)*Y j u v from fun _=>by ring]
        rw [hExpand]
        have h := mul_le_mul_of_nonneg_left
          (add_le_add_right (mul_le_mul_of_nonneg_left (hEY j u) (by norm_num : (0:ℝ)≤1/2)) 1) hPlus0
        nlinarith only [h,hb]) (by positivity) (by positivity) n t s
    exact H.1
  · have H := testExpectation_bounds P N (fun j u v=>(1+b^2/48)*(1-(b/8)*Y j u v)) hP
      (fun j u v=>mul_nonneg hMinus0 (by
        have h := mul_le_mul_of_nonneg_left (abs_le.mp (hY j u v)).2 (show 0≤b/8 by positivity)
        linarith only [h,hb₁]))
      (a:=0) (b:=1-b^2/16)
      (fun j u=>Finset.sum_nonneg (fun w _=>mul_nonneg (hP j u w)
        (mul_nonneg hMinus0 (by
          have h := mul_le_mul_of_nonneg_left (abs_le.mp (hY j u w)).2 (show 0≤b/8 by positivity)
          linarith only [h,hb₁]))))
      (fun j u=>by
        simp_rw [show ∀ v : Fin B→E,1-b/8*Y j u v=1+(-b/8)*Y j u v from fun _=>by ring]
        rw [hExpand]
        have h := mul_le_mul_of_nonneg_left
          (add_le_add_right (mul_le_mul_of_nonpos_left (hMean j u) (show -b/8≤0 from by linarith only [hb])) 1) hMinus0
        exact h.trans ((show (1+b^2/48)*(1+-b/8*(3*b/4))=(1+b^2/48)*(1-(b/8)*(3*b/4)) by ring).le.trans
          (minus_row_after_error hb hb₁))) le_rfl hUpper n t s
    exact H.2

#print axioms plus_factor_stable
#print axioms minus_factor_stable
#print axioms clipped_block_test_expectations
end PeakFlat.BlockTestStability
