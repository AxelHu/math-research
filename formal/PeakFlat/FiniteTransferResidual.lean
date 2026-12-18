import PeakFlat.LabeledPhaseTransfer
import Mathlib.Analysis.SpecificLimits.Normed

/-! Exact finite transfer recurrence and the vanishing effect of the
terminal residual. For the Fourier spectrum this permits taking the
path-phase limit without introducing an abstract infinite path law. -/
noncomputable section
namespace PeakFlat.FiniteTransferResidual
open Filter Topology PeakFlat.LabeledPhaseTransfer
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

theorem exact_transfer_residual (A : ℕ→X→L[ℂ] X) (u : ℕ→X)
    (hRec : ∀ t,u t=A t (u (t+1))) (t N : ℕ) :
    products A t N (u (t+N))=u t := by
  induction N generalizing t with
  | zero => simp [products]
  | succ N ih =>
    rw [products,ContinuousLinearMap.comp_apply,
      show t+(N+1)=t+1+N by omega,ih (t+1),←hRec]

theorem transfer_drop_terminal (A : ℕ→X→L[ℂ] X) (u : ℕ→X) (v : X)
    (hNorm : ∀ t,‖A t‖≤1) (hRec : ∀ t,u t=A t (u (t+1))) (t N : ℕ) :
    ‖products A t N v-u t‖≤‖v-u (t+N)‖ := by
  rw [←exact_transfer_residual A u hRec t N,←map_sub]
  exact ((products A t N).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (products_norm_le_one A hNorm t N))

theorem transfer_drop_terminal_limit (A : ℕ→X→L[ℂ] X) (u : ℕ→X) (v : X)
    (hNorm : ∀ t,‖A t‖≤1) (hRec : ∀ t,u t=A t (u (t+1)))
    (hU : Tendsto u atTop (𝓝 v)) (t : ℕ) :
    Tendsto (fun N=>products A t N v) atTop (𝓝 (u t)) := by
  have ht : Tendsto (fun N : ℕ=>t+N) atTop atTop := by simpa only [Nat.add_comm] using tendsto_add_atTop_nat t
  have h : Tendsto (fun N=>‖v-u (t+N)‖) atTop (𝓝 0) := by
    have H := (continuous_norm.tendsto (v-v)).comp
      (tendsto_const_nhds.sub (hU.comp ht) :
        Tendsto (fun N=>v-u (t+N)) atTop (𝓝 (v-v)))
    simpa only [Function.comp_apply,sub_self,norm_zero] using H
  have H₀ : Tendsto (fun N=>‖products A t N v-u t‖) atTop (𝓝 0) :=
    squeeze_zero (fun _=>norm_nonneg _) (transfer_drop_terminal A u v hNorm hRec t) h
  have H₁ : Tendsto (fun N=>products A t N v-u t) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr H₀
  simpa only [sub_add_cancel,zero_add] using H₁.add_const (u t)

theorem products_concat (A : ℕ→X→L[ℂ] X) (t m n : ℕ) :
    products A t (m+n)=(products A t m).comp (products A (t+m) n) := by
  induction m generalizing t with
  | zero => simp [products]
  | succ m ih =>
    ext x
    simp only [Nat.succ_add,products,ContinuousLinearMap.comp_apply]
    rw [ih (t+1),ContinuousLinearMap.comp_apply,
      show t+1+m=t+(m+1) by omega]

#print axioms transfer_drop_terminal_limit
#print axioms products_concat
end PeakFlat.FiniteTransferResidual
