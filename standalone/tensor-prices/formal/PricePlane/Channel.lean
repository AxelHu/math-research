module

public import PricePlane.Control

/-!
# The Hilbert-Schmidt estimate for simultaneous programming

The sender and receiver may be different contractions for every
control. The sole shared resource here is the middle map.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane.Channel

open Fintype LinearMap

abbrev Box (S : Type*) := EuclideanSpace ℂ S
abbrev Map (S T : Type*) := Box S →ₗ[ℂ] Box T

variable {R S T : Type*} [Fintype R] [Fintype S] [Fintype T]

def Small (A : Map R S) := ∀ v, ‖A v‖ ≤ ‖v‖

def mass (B : Map S T) := ∑ s, ‖B (EuclideanSpace.basisFun S ℂ s)‖^2

theorem parseval (x : Box S) :
    ‖x‖^2 = ∑ s, ‖inner ℂ (EuclideanSpace.basisFun S ℂ s) x‖^2 := by
  rw [← (EuclideanSpace.basisFun S ℂ).repr.norm_map x,PiLp.norm_sq_eq_of_L2]
  simp only [OrthonormalBasis.repr_apply_apply]

theorem mass_adjoint (B : Map S T) : mass (adjoint B) = mass B := by
  unfold mass
  simp only [parseval]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
  rw [adjoint_inner_right,norm_inner_symm]

theorem Small.adj {A : Map R S} (ha : Small A) : Small (adjoint A) := by
  intro y
  let x := adjoint A y
  have h := norm_inner_le_norm (𝕜 := ℂ) (A x) y
  rw [← adjoint_inner_right,show adjoint A y = x from rfl,inner_self_eq_norm_sq_to_K,
    norm_pow,RCLike.norm_ofReal,abs_of_nonneg (norm_nonneg _),sq] at h
  rcases (norm_nonneg x).eq_or_lt with hx|hx
  · exact hx.symm.le.trans (norm_nonneg _)
  · exact le_of_mul_le_mul_left (h.trans
      (mul_le_mul_of_nonneg_right (ha x) (norm_nonneg y))) hx

theorem Small.output {D : Map T R} (hd : Small D) (B : Map S T) :
    mass (D.comp B) ≤ mass B :=
  Finset.sum_le_sum fun _ _ => pow_le_pow_left₀ (norm_nonneg _) (hd _) _

theorem Small.input {A : Map R S} (ha : Small A) (B : Map S T) :
    mass (B.comp A) ≤ mass B := by
  rw [← mass_adjoint,adjoint_comp,← mass_adjoint B]
  exact ha.adj.output _

theorem parallelogram (B C : Map S T) :
    mass (B+C) + mass (B-C) = 2*(mass B + mass C) := by
  unfold mass
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => parallelogram_law_with_norm ℂ _ _

variable {J : Type*}

/-- One of the two signs can be chosen without exceeding the energy
budget. This avoids integrating over a random unitary. -/
theorem sign_choice (B : J → Map S T) (s : Finset J) :
    ∃ σ : J → Bool, mass (∑ j ∈ s, if σ j then B j else -B j) ≤ ∑ j ∈ s, mass (B j) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => true,by simp [mass]⟩
  | @insert i s hi ih =>
    obtain ⟨σ,hσ⟩ := ih
    let C := ∑ j ∈ s, if σ j then B j else -B j
    have h (b : Bool) :
        (∑ j ∈ insert i s, if Function.update σ i b j then B j else -B j) =
          C + if b then B i else -B i := by
      rw [Finset.sum_insert hi,Function.update_self,add_comm]
      refine congrArg (· + _) (Finset.sum_congr rfl ?_)
      intro j hj
      rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
    have hp := parallelogram C (B i)
    change mass C ≤ _ at hσ
    by_cases hx : mass (C+B i) ≤ mass (B i) + ∑ j ∈ s, mass (B j)
    · exact ⟨Function.update σ i true,by rw [h,Finset.sum_insert hi]; exact hx⟩
    · refine ⟨Function.update σ i false,?_⟩
      rw [h,Finset.sum_insert hi]
      change mass (C + -B i) ≤ _
      rw [← sub_eq_add_neg]
      linarith

end PhasePrices.Plane.Channel
