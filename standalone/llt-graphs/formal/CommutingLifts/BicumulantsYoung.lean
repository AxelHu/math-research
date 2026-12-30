module
public import CommutingLifts.BicumulantsVirtual
public import CommutingLifts.BicumulantsIntrinsic

/-!
# The projector for a partition computes bialternant extraction
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

universe w
open Equiv Matrix
namespace Fourier
variable {B K : Type*} [Fintype B] [Field K] (c : Perm B → K)

theorem action (x : Perm B → K) :
    op (regular K (Perm B)) c x = Convolution.op c *ᵥ x := by
  funext σ
  rw [op,LinearMap.sum_apply,Finset.sum_apply]
  apply Fintype.sum_equiv (Equiv.mulRight σ)
  intro g
  change c g * x ((g⁻¹)⁻¹ * σ) = c (g * σ * σ⁻¹) * x (g * σ)
  rw [inv_inv,mul_inv_cancel_right]

theorem idem (h : Projection c) : Convolution.op c * Convolution.op c = Convolution.op c := by
  ext σ τ
  have ht := DFunLike.congr_fun h (Pi.single τ 1)
  rw [mul_apply_eq_comp,action,action,mulVec_mulVec,mulVec_single_one,mulVec_single_one] at ht
  exact congrFun ht σ

open Alternant

theorem young (K B : Type*) [Field K] [CharZero K] [Fintype B]
    {n : ℕ} {a : Fin n → ℕ} (ha : Antitone a) (hs : ∑ i, a i = Fintype.card B) :
    ∃ c : Perm B → K, Convolution.op c * Convolution.op c = Convolution.op c ∧
      ∀ {M : Type w} [AddCommGroup M] [Module K M] [Module.Finite K M]
        (μ : Perm B →* Module.End K M),
        (finrank K (op μ c).range : ℤ) = extract a (Alternant.rank μ) := by
  have hp := pair_delta K ha hs pos
  have hn := pair_delta K ha hs neg
  rw [ite_eq_left (show pos (1 : Perm (Fin n)) from sign_one)] at hp
  rw [ite_eq_right (show ¬neg (1 : Perm (Fin n)) from fun e => e sign_one)] at hn
  obtain ⟨t,ht,hv⟩ := reduce ((Alternant.action B a pos).perm K)
    ((Alternant.action B a neg).perm K) ((Alternant.action B a pos).perm K) (by omega) (by omega)
  refine ⟨t,idem t ht,?_⟩
  intro M _ _ _ μ
  rw [young_formula]
  exact hv μ

end Fourier

end Bicumulants

end
end CommutingLifts
