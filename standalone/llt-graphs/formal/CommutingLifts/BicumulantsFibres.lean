module
public import CommutingLifts.BicumulantsBoard

/-!
# Permutations within the diagrams and the product of their signs
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Bicumulants

open Finset Module Cumulants
open scoped Classical

open Equiv

namespace Fibres
variable {B G : Type*} (t : B → G)

abbrev Piece (g : G) := {i : B // t i = g}

abbrev Internal := (g : G) → Perm (Piece t g)

def pack (τ : Internal t) : Perm B := (Equiv.sigmaFiberEquiv t).permCongr
  (Perm.sigmaCongrRight τ)

theorem pack_apply (τ : Internal t) (i : B) :
    pack t τ i = (τ (t i) ⟨i,rfl⟩).val := rfl

theorem on_piece (τ : Internal t) {g} (i : Piece t g) :
    pack t τ i.val = (τ g i).val := by
  rcases i with ⟨i,rfl⟩
  rfl

theorem keeps (τ : Internal t) (i : B) : t (pack t τ i) = t i :=
  (τ (t i) ⟨i,rfl⟩).property

theorem pack_injective : Function.Injective (pack t) := by
  intro τ υ he
  funext g
  apply Equiv.ext
  intro i
  exact Subtype.ext (by rw [← on_piece,← on_piece,he])

theorem reaches (σ : Perm B) (h : ∀ i, t (σ i) = t i) : ∃ τ, pack t τ = σ := by
  let τ (g : G) : Perm (Piece t g) :=
    σ.subtypePerm (p := fun x => t x = g) (fun i => by rw [h])
  refine ⟨τ,Equiv.ext fun i => ?_⟩
  rfl

def active (τ : Internal t) (S : Finset G) : Internal t :=
  fun g => if g ∈ S then τ g else 1

theorem at_insert (τ : Internal t) {S : Finset G} {g : G} (hg : g ∉ S) :
    pack t (active t τ (insert g S)) = pack t (active t τ S) * Perm.ofSubtype (τ g) := by
  apply Equiv.ext
  intro i
  rw [Perm.mul_apply]
  by_cases h : t i = g
  · subst g
    rw [Perm.ofSubtype_apply_of_mem (a := i) (τ (t i)) (show t i = t i from rfl),on_piece,pack_apply]
    simp [active,hg]
  · rw [Perm.ofSubtype_apply_of_not_mem (a := i) (τ g) h,pack_apply,pack_apply]
    simp [active,h]

theorem active_sign [Fintype B] (τ : Internal t) (S : Finset G) :
    Perm.sign (pack t (active t τ S)) = ∏ g ∈ S, Perm.sign (τ g) := by
  induction S using Finset.induction_on with
  | empty =>
    have he : pack t (active t τ ∅) = 1 := by
      ext i
      simp [pack_apply,active]
    rw [he,map_one,prod_empty]
  | @insert g S h ih =>
    rw [at_insert t τ h,Perm.sign_mul,ih,Perm.sign_ofSubtype,prod_insert h,mul_comm]

theorem sign [Fintype B] [Fintype G] (τ : Internal t) :
    Perm.sign (pack t τ) = ∏ g, Perm.sign (τ g) := by
  have he : active t τ univ = τ := by funext g; simp [active]
  simpa only [he] using active_sign t τ univ

end Fibres

end Bicumulants

end
end CommutingLifts
