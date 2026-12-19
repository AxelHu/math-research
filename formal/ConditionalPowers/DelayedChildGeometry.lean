import ConditionalPowers.RealStopGeometry
import Mathlib.Tactic
noncomputable section
open Real Set MeasureTheory
namespace ConditionalPowers.DelayedChildGeometry
open OrdinaryStop TransferStops ClockComposition ClockFrames StoppedAffineProduct RealStopGeometry
variable {I : Type*} [Fintype I] {A T : I→Type*}
  [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)]

/-- Uniform under all incurred overshoots, including an arm whose next
word is empty. No lower bound on the remaining time is required. -/
theorem distance (L : ∀ i,A i→T i→L[ℝ] T i) (b : ∀ i,A i→T i) (code : ∀ i,(ℕ→A i)→T i)
    (rec : ∀ i z,code i z=b i (z 0)+L i (z 0) (code i (fun j=>z (j+1))))
    (d : ∀ i,A i→ℝ) (hL : ∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖)
    (J B:ℝ) (r:I→ℝ) (hr:∀ i,r i≤B) (N:I→ℕ)
    (hN:∀ i x,J-r i≤elapsed (d i) x (N i)) (pad : ∀ i,A i)
    (R:ℝ) (hR:0≤R) (hb:∀ z,‖eval code z‖≤R) (z:Addr A) :
    let W:=read d (fun i=>J-r i) N hN pad
    ‖eval code z-shift L b N pad (W z)‖≤exp B*R*exp (-J) := by
  intro W
  let k:=fun i=>(W z i).1.val
  let t:=fun i=>drop (z i) (k i)
  have ht := split L b code rec d _ N hN pad z 1 one_ne_zero
  change eval code z=shift L b N pad (W z)+ (1:ℝ)⁻¹ • frame L 1 N pad (W z) (eval code t) at ht
  rw [ht,add_sub_cancel_left,inv_one,one_smul]
  apply (pi_norm_le_iff_of_nonneg (show 0≤exp B*R*exp (-J) by positivity)).mpr
  intro i
  change ‖(1:ℝ) • wordLinear (L i) (k i) (complete N pad (W z) i) (code i (t i))‖≤_
  rw [one_smul,wordLinear_exact_scale (L i) (d i) (hL i)]
  have he := elapsed_eq_prefix (d i) (complete N pad (W z) i) (z i) (k i)
      (realized_word_agrees _ _ _ _ _ _)
  have hh : J-r i≤elapsed (d i) (z i) (k i) := cutIndex_hits (d i) _ _ (hN i) _
  have hscale : exp (-elapsed (d i) (complete N pad (W z) i) (k i))≤exp (B-J) :=
    exp_le_exp.mpr (by rw [he];linarith [hr i])
  calc
    _ ≤ exp (B-J)*R := mul_le_mul hscale ((norm_le_pi_norm (eval code t) i).trans (hb t)) (norm_nonneg _) (exp_pos _).le
    _ = _ := by rw [sub_eq_add_neg,exp_add];ring
#print axioms distance
end ConditionalPowers.DelayedChildGeometry
