module

public import FourGame.Product

@[expose] public section

/-!
# The two spectral projections of a Hermitian involution

Answers are bits. Their associated signs are +1 and -1.
For each local observable A the two projections are (I ± A)/2.
-/

noncomputable section

namespace FourGame

open Finset
open scoped InnerProductSpace ComplexConjugate

def sign : Bool → ℂ
  | false => 1
  | true => -1

variable {X : Type*}

def proj (A : Operator X) (s : Bool) : Operator X :=
  (2 : ℂ)⁻¹ • (LinearMap.id + sign s • A)

theorem proj_apply (A : Operator X) (s : Bool) (v : Space X) :
    proj A s v = (2 : ℂ)⁻¹ • (v + sign s • A v) := rfl

theorem proj_symmetric [Fintype X] {A : Operator X} (hs : A.IsSymmetric) (s : Bool) :
    (proj A s).IsSymmetric := by
  have hi : (LinearMap.id : Operator X).IsSymmetric := fun _ _ => rfl
  have ha : conj (sign s) = sign s := by cases s <;> simp [sign]
  exact LinearMap.IsSymmetric.smul (by rw [map_inv₀, map_ofNat]) (hi.add (LinearMap.IsSymmetric.smul ha hs))

theorem proj_complete (A : Operator X) : ∑ s, proj A s = LinearMap.id := by
  rw [Fintype.sum_bool, proj, proj, ← smul_add]
  simp only [sign, neg_smul, one_smul]
  rw [add_add_add_comm, neg_add_cancel, add_zero, ← two_smul ℂ, inv_smul_smul₀ (by norm_num)]

theorem proj_times {A : Operator X} (hi : Function.Involutive A) (s : Bool) (v : Space X) :
    proj A s (A v) = sign s • proj A s v := by
  rw [proj_apply, proj_apply, hi v, smul_comm (sign s), smul_add (sign s), smul_smul (sign s)]
  have he : sign s * sign s = 1 := by cases s <;> simp [sign]
  rw [he, one_smul, add_comm]

theorem proj_idempotent {A : Operator X} (hi : Function.Involutive A) (s : Bool) (v : Space X) :
    proj A s (proj A s v) = proj A s v := by
  calc
    _ = proj A s ((2 : ℂ)⁻¹ • (v + sign s • A v)) := rfl
    _ = _ := by
      rw [map_smul, map_add, map_smul, proj_times hi, smul_smul]
      have he : sign s * sign s = 1 := by cases s <;> simp [sign]
      rw [he, one_smul, ← two_smul ℂ, inv_smul_smul₀ (by norm_num)]

theorem proj_orthogonal {A : Operator X} (hi : Function.Involutive A)
    (s t : Bool) (hst : s ≠ t) (v : Space X) : proj A s (proj A t v) = 0 := by
  calc
    _ = proj A s ((2 : ℂ)⁻¹ • (v + sign t • A v)) := rfl
    _ = _ := by
      rw [map_smul, map_add, map_smul, proj_times hi, smul_smul]
      have he : sign t * sign s = -1 := by cases s <;> cases t <;> simp_all [sign]
      rw [he, neg_one_smul, add_neg_cancel, smul_zero]

end FourGame
