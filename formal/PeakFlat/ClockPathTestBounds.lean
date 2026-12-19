import PeakFlat.ReadingsFromClippedPaths
import PeakFlat.BlockTestStability

/-! Transfer the conditional block means to the positive and negative
whole-path tests with the original coefficient at each center.
The assumptions are explicit block estimates, not assumed moments
of the true convolution measure. -/
noncomputable section
namespace PeakFlat.ClockPathTestBounds
open Finset
open PeakFlat.ReadingsFromClippedPaths PeakFlat.BlockTestStability PeakFlat.BlockExpectation
  PeakFlat.FiniteClockPaths
variable {S E : Type*} [Fintype E]

def pathPhaseTest (next : S→E→S) (L : ℕ→ℕ→S→E→ℂ)
    (n N : ℕ) (s : S) (α : ℝ) (w : Fin N→E) : ℝ :=
  ∏ j : Fin n,(1+α*(pathProduct next (L j) 0 N s w).re)

theorem whole_path_test_moments (p : S→E→ℝ) (next : S→E→S)
    (hp : ∀ s e,0≤p s e) (hMass : ∀ s,∑ e,p s e=1) (B T : ℕ)
    (L : ℕ→ℕ→S→E→ℂ) (hL : ∀ j t s e,‖L j t s e‖=1)
    {b : ℝ} (hb : 0≤b) (hb₁ : b≤1) (n : ℕ) (s : S)
    (hMean : ∀ j u,3*b/4≤
      ∑ v : Fin B→E,weight p next B u v*(pathProduct next (L j) (j*B) B u v).re)
    (hErr : ∀ (j : Fin n) (w : Fin (horizon B T n)→E),
      ‖pathProduct next (L j) 0 (horizon B T n) s w-
        pathProduct next (clip B L j) 0 (horizon B T n) s w‖≤b/12) :
    (1+b/4)^n≤∑ w : Fin (horizon B T n)→E,
      weight p next (horizon B T n) s w*pathPhaseTest next L n (horizon B T n) s (1/2) w ∧
    (∑ w : Fin (horizon B T n)→E,
      weight p next (horizon B T n) s w*pathPhaseTest next L n (horizon B T n) s (-b/8) w)≤
      (1-b^2/16)^n := by
  let N := horizon B T n
  let Y j u (v : Fin B→E) := (pathProduct next (L j) (j*B) B u v).re
  have hY j u v : |Y j u v|≤1 :=
    (Complex.abs_re_le_norm _).trans_eq (pathProduct_norm_one next (L j) (hL j) _ _ _ _)
  obtain ⟨hPlus,hMinus⟩ := clipped_block_test_expectations p next hp hMass B T Y hY hb hb₁ hMean 0 n s
  let X (w : Fin N→E) (j : Fin n) := (pathProduct next (L j) 0 N s w).re
  let Z (w : Fin N→E) := blockReadings next B T Y 0 n s w
  have hXZ (w : Fin N→E) (j : Fin n) : |X w j-Z w j|≤b/12 := by
    have e := actual_clipped_block_reading next B T L 0 n s w j
    simp only [Nat.zero_add,Nat.zero_mul] at e
    rw [show Z w j=(pathProduct next (clip B L j) 0 N s w).re from e.symm]
    unfold X
    rw [←Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (hErr j w)
  have hX (w : Fin N→E) (j : Fin n) : |X w j|≤1 :=
    (Complex.abs_re_le_norm _).trans_eq (pathProduct_norm_one next (L j) (hL j) _ _ _ _)
  have hZ (w : Fin N→E) (j : Fin n) : |Z w j|≤1 := by
    have e := actual_clipped_block_reading next B T L 0 n s w j
    simp only [Nat.zero_add,Nat.zero_mul] at e
    rw [show Z w j=(pathProduct next (clip B L j) 0 N s w).re from e.symm]
    refine (Complex.abs_re_le_norm _).trans_eq (pathProduct_norm_one _ _ (fun t u e=>?_ ) _ _ _ _)
    unfold clip
    split <;> simp only [hL,norm_one]
  have hPF (w : Fin N→E) :
      blockProduct next B T (fun j u v=>(1-b/12)*(1+Y j u v/2)) 0 n s w≤
        pathPhaseTest next L n N s (1/2) w := by
    rw [blockProduct_eq_product next B T Y (fun y=>(1-b/12)*(1+y/2))]
    have H := Finset.prod_le_prod (s:=(Finset.univ : Finset (Fin n)))
      (fun j _=>mul_nonneg (show 0≤1-b/12 by linarith only [hb₁])
        (show 0≤1+Z w j/2 by linarith only [(abs_le.mp (hZ w j)).1]))
      (fun j _=>(plus_factor_stable hb hb₁ (hX w j) (hZ w j) (hXZ w j)).2)
    simpa only [pathPhaseTest,X,Z,div_eq_mul_inv,mul_comm _ (2⁻¹:ℝ),one_mul,mul_one] using H
  have hMF (w : Fin N→E) :
      pathPhaseTest next L n N s (-b/8) w≤
        blockProduct next B T (fun j u v=>(1+b^2/48)*(1-(b/8)*Y j u v)) 0 n s w := by
    rw [blockProduct_eq_product next B T Y (fun y=>(1+b^2/48)*(1-(b/8)*y))]
    have H := Finset.prod_le_prod (s:=(Finset.univ : Finset (Fin n)))
      (fun j _=>(minus_factor_stable hb hb₁ (hX w j) (hZ w j) (hXZ w j)).1)
      (fun j _=>(minus_factor_stable hb hb₁ (hX w j) (hZ w j) (hXZ w j)).2)
    convert H using 1
    unfold pathPhaseTest
    apply Finset.prod_congr rfl
    intro j _
    unfold X
    ring
  exact ⟨hPlus.trans (Finset.sum_le_sum (fun w _=>mul_le_mul_of_nonneg_left (hPF w) (weight_nonneg p next hp _ _ _))),
    (Finset.sum_le_sum (fun w _=>mul_le_mul_of_nonneg_left (hMF w) (weight_nonneg p next hp _ _ _))).trans hMinus⟩

#print axioms whole_path_test_moments
end PeakFlat.ClockPathTestBounds
