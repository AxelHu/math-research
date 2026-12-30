module

public import PricePlane.Contraction

/-!
# The program subspace

The full exterior space avoids choosing a central layer when programming
a controlled operation. The image and kernel of every nonzero contraction
coincide. Consequently the same input dimension works for every control.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane

open Matrix

variable {I : Type*} [LinearOrder I] [Fintype I]

theorem range_eq_kernel (x : I → ℂ) (hx : 0 < energy x) :
    LinearMap.range (act (contract x)) = LinearMap.ker (act (contract x)) := by
  let D := contract x
  ext v
  rw [LinearMap.mem_range,LinearMap.mem_ker]
  constructor
  · rintro ⟨u,rfl⟩
    rw [← act_mul,contract_square]
    simp [act]
  · intro hv
    have he : act D (act Dᴴ v) + act Dᴴ (act D v) = (energy x : ℂ) • v := by
      rw [← act_mul,← act_mul,← act_add,contract_gram,act_scalar]
    change act D v = 0 at hv
    rw [hv,map_zero,add_zero] at he
    refine ⟨(energy x : ℂ)⁻¹ • act Dᴴ v,?_⟩
    change act D _ = _
    rw [map_smul,he,inv_smul_smul₀ (Complex.ofReal_ne_zero.mpr hx.ne')]

theorem kernel_twice (x : I → ℂ) (hx : 0 < energy x) :
    2 * Module.finrank ℂ (LinearMap.ker (act (contract x))) = 2 ^ Fintype.card I := by
  have h := (act (contract x)).finrank_range_add_finrank_ker
  rw [range_eq_kernel x hx,← two_mul,finrank_euclideanSpace,Fintype.card_finset] at h
  exact h

def programSize (I : Type*) [Fintype I] : ℕ := 2 ^ (Fintype.card I - 1)

abbrev Register (I : Type*) [Fintype I] := EuclideanSpace ℂ (Fin (programSize I))

omit [LinearOrder I] in
theorem program_twice (I : Type*) [Fintype I] [Nonempty I] :
    2 * programSize I = Fintype.card (Finset I) := by
  rw [programSize, Fintype.card_finset,mul_comm,← pow_succ,
    Nat.sub_add_cancel Fintype.card_pos]

variable [Nonempty I]

/-- A program is an isometric encoding of a register of fixed size
inside the kernel for the chosen coefficient vector. -/
theorem program (x : I → ℂ) (hx : 0 < energy x) :
    ∃ J : Register I →ₗᵢ[ℂ] Space I, ∀ v, act (contract x) (J v) = 0 := by
  let K := LinearMap.ker (act (contract x))
  have hk : Module.finrank ℂ K = programSize I := by
    apply Nat.mul_left_cancel (show 0 < 2 by decide)
    rw [program_twice,Fintype.card_finset]
    exact kernel_twice x hx
  let e := ((stdOrthonormalBasis ℂ K).reindex (finCongr hk)).repr.symm
  exact ⟨K.subtypeₗᵢ.comp e.toLinearIsometry,fun v => (e v).property⟩

section Adjoint
variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  [InnerProductSpace ℂ E] [InnerProductSpace ℂ F] [FiniteDimensional ℂ E] [FiniteDimensional ℂ F]

theorem adjoint_cancel (J : E →ₗᵢ[ℂ] F) (v : E) :
    LinearMap.adjoint J.toLinearMap (J v) = v := by
  apply ext_inner_left ℂ
  intro u
  rw [LinearMap.adjoint_inner_right]
  exact J.inner_map_map u v

theorem adjoint_bound (J : E →ₗᵢ[ℂ] F) (v : F) :
    ‖LinearMap.adjoint J.toLinearMap v‖ ≤ ‖v‖ := by
  let u := LinearMap.adjoint J.toLinearMap v
  have h := norm_inner_le_norm (𝕜 := ℂ) (J.toLinearMap u) v
  rw [← LinearMap.adjoint_inner_right,show LinearMap.adjoint J.toLinearMap v = u from rfl,
    inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)] at h
  change ‖u‖ ^ 2 ≤ ‖J u‖ * ‖v‖ at h
  rw [J.norm_map,sq] at h
  rcases (norm_nonneg u).eq_or_lt with hu|hu
  · exact hu.symm.le.trans (norm_nonneg _)
  · exact le_of_mul_le_mul_left h hu

end Adjoint

variable {x : I → ℂ}

/-- The decoder depends on the same vector and encoding as the sender. -/
def decoder (x : I → ℂ) (J : Register I →ₗᵢ[ℂ] Space I) : Space I →ₗ[ℂ] Register I :=
  (LinearMap.adjoint J.toLinearMap).comp (act (contract x))

omit [Nonempty I] in
theorem decoder_bound (x : I → ℂ) (J : Register I →ₗᵢ[ℂ] Space I) (v : Space I) :
    ‖decoder x J v‖ ^ 2 ≤ energy x * ‖v‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (adjoint_bound J _) 2).trans (act_bound (contract_gram x) v)

omit [Nonempty I] in
theorem decode_create {J : Register I →ₗᵢ[ℂ] Space I}
    (hJ : ∀ v, act (contract x) (J v) = 0) (v : Register I) (i : I) :
    decoder x J (act (create i) (J v)) = x i • v := by
  have he := congrArg (fun M => act M (J v)) (contract_create x i)
  rw [act_add,act_mul,act_mul,hJ,map_zero,add_zero,act_scalar] at he
  rw [decoder,LinearMap.comp_apply,he,map_smul,adjoint_cancel]

end PhasePrices.Plane
