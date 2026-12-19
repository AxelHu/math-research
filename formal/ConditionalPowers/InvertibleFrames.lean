import ConditionalPowers.NormalizedWordOperator
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Real
namespace ConditionalPowers.InvertibleFrames
open OrdinaryStop TransferStops ClockFrames StoppedAffineProduct NormalizedWordOperator
variable {I:Type*} [Fintype I] {A T:I→Type*}
  [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)]

/-- Lower singular values of normalized frames stay uniformly positive,
including their limits. Closing the frame family in the ambient space
introduces no singular map. -/
theorem lower (L:∀ i,A i→T i→L[ℝ]T i) (d:∀ i,A i→ℝ) (pad:∀ i,A i)
    (hL:∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖) {B:ℝ} (hB:0≤B) (hmax:∀ i a,d i a≤B)
    (F:(∀ i,T i)→L[ℝ](∀ i,T i)) (hF:F∈closure (frames L d pad)) (x:∀ i,T i) :
    ‖x‖≤exp B*‖F x‖ := by
  let H:Set ((∀ i,T i)→L[ℝ](∀ i,T i)) := {G | ‖x‖≤exp B*‖G x‖}
  have hc:IsClosed H:=isClosed_le continuous_const (continuous_const.mul (continuous_id.clm_apply continuous_const).norm)
  apply closure_minimal (t:=H) _ hc hF
  rintro _ ⟨M,hM,N,hN,z,rfl⟩
  let W:=read d (fun _=>log M) N hN pad
  let G:=op L M N pad (W z)
  change ‖x‖≤exp B*‖G x‖
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (exp_pos _).le (norm_nonneg _))).mpr
  intro i
  let k:ℕ:=(W z i).1.val
  have he := elapsed_eq_prefix (d i) (complete N pad (W z) i) (z i) k (realized_word_agrees _ _ _ _ _ _)
  have hres:elapsed (d i) (z i) k-log M≤B := (residual d (log_nonneg hM) hB hmax N hN z i).2
  have hMe : 0<M:=zero_lt_one.trans_le hM
  have he₁ : 1≤exp B*(M*exp (-elapsed (d i) (z i) k)) := by
    rw [←exp_log hMe,←exp_add,←exp_add]
    exact one_le_exp (by linarith)
  calc
    ‖x i‖ ≤ (exp B*(M*exp (-elapsed (d i) (z i) k)))*‖x i‖ := le_mul_of_one_le_left (norm_nonneg _) he₁
    _ = exp B*‖(G x) i‖ := by
      change _=exp B*‖M • wordLinear (L i) k (complete N pad (W z) i) (x i)‖
      rw [norm_smul_of_nonneg hMe.le,wordLinear_exact_scale _ _ (hL i),he]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (norm_le_pi_norm _ i) (exp_pos _).le

theorem bijective [∀ i,FiniteDimensional ℝ (T i)] (L:∀ i,A i→T i→L[ℝ]T i)
    (d:∀ i,A i→ℝ) (pad:∀ i,A i) (hL:∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖)
    {B:ℝ} (hB:0≤B) (hmax:∀ i a,d i a≤B)
    (F:(∀ i,T i)→L[ℝ](∀ i,T i)) (hF:F∈closure (frames L d pad)) : Function.Bijective F := by
  have hi : Function.Injective F := by
    intro x y h
    have hh:=lower L d pad hL hB hmax F hF (x-y)
    rw [map_sub,h,sub_self,norm_zero,mul_zero] at hh
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hh)
  exact ⟨hi,(LinearMap.injective_iff_surjective (f:=F.toLinearMap)).mp hi⟩

/-- A group closed among invertible maps and containing the word frames
contains their entire compact ambient closure. -/
theorem closure_in_group [∀ i,FiniteDimensional ℝ (T i)] (L:∀ i,A i→T i→L[ℝ]T i)
    (d:∀ i,A i→ℝ) (pad:∀ i,A i) (hL:∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖)
    {B:ℝ} (hB:0≤B) (hmax:∀ i a,d i a≤B)
    (G:Set ((∀ i,T i)→L[ℝ](∀ i,T i))) (hword:frames L d pad⊆G)
    (hrel:∀ F∈closure G,Function.Bijective F → F∈G) : closure (frames L d pad)⊆G :=
  fun F hF=>hrel F (closure_mono hword hF) (bijective L d pad hL hB hmax F hF)
#print axioms closure_in_group
end ConditionalPowers.InvertibleFrames
