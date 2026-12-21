import Mathlib.Analysis.InnerProductSpace.PiL2
import PairedEntropy.ScalarBins

/-! One Gram-Schmidt step in a real inner product space, with a quantitative distance lift. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

open scoped RealInnerProductSpace
open Module

namespace PairedEntropy


variable {E I K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def remove (e x : E) := x - ⟪e,x⟫ • e

def cut (U : Submodule ℝ E) (e : E) := (ℝ ∙ e)ᗮ ⊓ U

theorem cut_dim [FiniteDimensional ℝ E] {U : Submodule ℝ E} {n : ℕ}
    (hu : finrank ℝ U = n+1) {e : E} (he : e ∈ U) (h₁ : ‖e‖ = 1) :
    finrank ℝ (cut U e) = n := by
  have ht := Submodule.finrank_add_inf_finrank_orthogonal
    ((Submodule.span_singleton_le_iff_mem _ _).mpr he)
  have hn : e ≠ 0 := by intro h; simp [h] at h₁
  rw [finrank_span_singleton hn,hu] at ht
  unfold cut
  omega

theorem residual_mem {U : Submodule ℝ E} {e x : E} (he : e ∈ U)
    (h₁ : ‖e‖ = 1) (hx : x ∈ U) : remove e x ∈ cut U e := by
  refine ⟨Submodule.mem_orthogonal_singleton_iff_inner_right.mpr ?_,
    U.sub_mem hx (U.smul_mem _ he)⟩
  rw [remove,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,h₁]
  ring

theorem residual_inner {e : E} (h₁ : ‖e‖ = 1) (x y : E) :
    ⟪remove e x,remove e y⟫ = ⟪x,y⟫ - ⟪e,x⟫ * ⟪e,y⟫ := by
  rw [remove,remove,inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_right,
    real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
    h₁,real_inner_comm e x]
  ring

theorem residual_norm {e : E} (h₁ : ‖e‖ = 1) (x : E) : ‖remove e x‖ ≤ ‖x‖ := by
  have h := residual_inner h₁ x x
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at h
  nlinarith only [h,sq_nonneg (⟪e,x⟫),norm_nonneg x]

theorem dist_lift {e : E} (h₁ : ‖e‖ = 1) (x y : E) :
    dist x y ≤ dist (remove e x) (remove e y) + |⟪e,x⟫-⟪e,y⟫| := by
  have h : remove e x - remove e y + (⟪e,x⟫-⟪e,y⟫) • e = x-y := by
    rw [remove,remove,sub_smul]; abel
  have ht := norm_add_le (remove e x - remove e y) ((⟪e,x⟫-⟪e,y⟫) • e)
  rw [h,norm_smul,h₁,mul_one,Real.norm_eq_abs] at ht
  rwa [dist_eq_norm,dist_eq_norm]

def tight (S : Finset I) (x : I → E) (B t : ℝ) :=
  ∀ i ∈ S, ∀ j ∈ S, B * dist (x i) (x j) ≤ t

theorem tight_lift {S R : Finset I} {x : I → E} {B t c : ℝ} {e : E}
    (he : ‖e‖ = 1) (hb : 0 ≤ B) (hr : R ⊆ S)
    (hs : ∀ i ∈ S, ∀ j ∈ S, B*|⟪e,x i⟫-⟪e,x j⟫| ≤ c)
    (ht : tight R (fun i => remove e (x i)) B t) :
    tight R x B (t+c) := by
  intro i hi j hj
  apply (mul_le_mul_of_nonneg_left (dist_lift he (x i) (x j)) hb).trans
  rw [mul_add]
  exact add_le_add (ht i hi j hj) (hs i (hr hi) j (hr hj))

end PairedEntropy
