module
public import CommutingLifts.CumulantsSchur

/-!
# A rank-one map with prescribed Reynolds average
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Virtual
namespace Fourier

variable {G K A : Type*} [Group G] [Fintype G] [Field K] [AddCommGroup A] [Module K A]
    (ρ : G →* Module.End K A)

theorem identity [CharZero K] : average ρ ρ LinearMap.id = LinearMap.id := by
  ext x
  rw [average_apply]
  have h (g : G) : ρ g (ρ g⁻¹ x) = x := by
    rw [← mul_apply_eq_comp (ρ _),← map_mul,mul_inv_cancel,map_one,
      one_apply_eq_self]
  simp only [LinearMap.id_apply,h,sum_const,card_univ]
  rw [← Nat.cast_smul_eq_nsmul K,inv_smul_smul₀
    (Nat.cast_ne_zero.mpr (Fintype.card_pos (α := G)).ne')]

theorem nonzero [CharZero K] [Module.Finite K A] (hh : pairing ρ ρ = 1) :
    ∃ (φ : A →ₗ[K] K) (v : A), average ρ ρ (φ.smulRight v) ≠ 0 := by
  let b := Module.finBasis K A
  have he : ∑ i, average ρ ρ ((b.coord i).smulRight (b i)) = LinearMap.id := by
    conv_rhs => rw [← identity ρ]
    ext x
    rw [LinearMap.sum_apply,average_apply]
    simp only [average_apply,LinearMap.smulRight_apply]
    rw [← Finset.smul_sum,Finset.sum_comm]
    congr 1
    apply sum_congr rfl
    intro g _
    rw [← map_sum,LinearMap.id_apply]
    exact congrArg (ρ g) (b.sum_repr _)
  by_contra! hn
  simp only [hn,sum_const_zero] at he
  have : Subsingleton A := ⟨fun x y => by
    simpa using (DFunLike.congr_fun he.symm x).trans (DFunLike.congr_fun he y)⟩
  have : Subsingleton (hom ρ ρ) := inferInstance
  rw [pairing,finrank_zero_of_subsingleton] at hh
  norm_num at hh

theorem choose_pair [CharZero K] [Module.Finite K A] (hh : pairing ρ ρ = 1) :
    ∃ (φ : A →ₗ[K] K) (v : A), average ρ ρ (φ.smulRight v) = LinearMap.id := by
  obtain ⟨φ,v,hn⟩ := nonzero ρ hh
  let p : hom ρ ρ := ⟨_,average_mem ρ ρ (φ.smulRight v)⟩
  have hp : p ≠ 0 := fun e => hn (congrArg Subtype.val e)
  have hf : finrank K (hom ρ ρ) = 1 := by unfold pairing at hh; exact_mod_cast hh
  obtain ⟨a,ha⟩ := (finrank_eq_one_iff_of_ne_zero' p hp).mp hf ⟨_,id_mem ρ⟩
  refine ⟨a • φ,v,?_⟩
  have he : a • average ρ ρ (φ.smulRight v) = LinearMap.id := congrArg Subtype.val ha
  refine Eq.trans ?_ he
  ext x
  rw [LinearMap.smul_apply,average_apply,average_apply,smul_comm a]
  simp only [LinearMap.smulRight_apply,LinearMap.smul_apply,smul_eq_mul,mul_smul,map_smul,Finset.smul_sum]

end Fourier

end Bicumulants

end
end CommutingLifts
