module
public import CommutingLifts.MarkedLayersBinary

/-!
# The actual commuting-pair bijection inside the automorphism group of the binary defect
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MarkedLayers

open Finset
open scoped Classical

namespace Small

open SemidirectProduct Frobenius

def flip : Ω :=
  AddEquiv.toMultiplicative
    { toFun := fun x => (x.1, swap x.2)
      invFun := fun x => (x.1, swap x.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }

theorem flip_conjugates (i : C) :
    flip * embed false (inr i) * flip⁻¹ = embed true (inr i) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply MulEquiv.ext
  intro v
  apply congrArg Multiplicative.ofAdd
  change (frob i v.toAdd.1, swap (frob i v.toAdd.2)) =
    (frob i v.toAdd.1, frob i⁻¹ (swap v.toAdd.2))
  rw [reverse]

theorem kernel_same (a : A) : embed false (inl a) = embed true (inl a) := by
  apply MulEquiv.ext
  intro v
  change Multiplicative.ofAdd (linearAction false (inl a) v.toAdd) =
    Multiplicative.ofAdd (linearAction true (inl a) v.toAdd)
  simp [linearAction, sign]

theorem fibre (i j : C) :
    ∃ e : solutions (action false) i j ≃ solutions (action true) i j, ∀ z, ∃ b : Ω,
      b * embed false ⟨z.val.1,i⟩ * b⁻¹ = embed true ⟨(e z).val.1,i⟩ ∧
      b * embed false ⟨z.val.2,j⟩ * b⁻¹ = embed true ⟨(e z).val.2,j⟩ :=
  same_profile _ (free false) _ (free true) _ _ kernel_same _ flip_conjugates i j

abbrev Pairs (b : Bool) := {z : E b × E b // Commute z.1 z.2}

def bundle (b : Bool) : Pairs b ≃ Σ ij : C × C, solutions (action b) ij.1 ij.2 where
  toFun z := ⟨(z.val.1.right, z.val.2.right),
    ⟨(z.val.1.left, z.val.2.left), z.property⟩⟩
  invFun z := ⟨(⟨z.2.val.1,z.1.1⟩, ⟨z.2.val.2,z.1.2⟩), z.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem paired : ∃ e : Pairs false ≃ Pairs true, ∀ z, ∃ b : Ω,
    b * embed false z.val.1 * b⁻¹ = embed true (e z).val.1 ∧
    b * embed false z.val.2 * b⁻¹ = embed true (e z).val.2 := by
  choose map hm using fibre
  let combined := Equiv.sigmaCongrRight (fun ij : C × C => map ij.1 ij.2)
  refine ⟨(bundle false).trans (combined.trans (bundle true).symm), fun z => ?_⟩
  exact hm _ _ ((bundle false z).2)

theorem collision :
    IsEmpty (E false ≃* E true) ∧
    (∀ b, Function.Injective (embed b)) ∧
    ∃ e : Pairs false ≃ Pairs true, ∀ z, ∃ b : Ω,
      b * embed false z.val.1 * b⁻¹ = embed true (e z).val.1 ∧
      b * embed false z.val.2 * b⁻¹ = embed true (e z).val.2 :=
  ⟨nonisomorphic, faithful, paired⟩

end Small

end MarkedLayers

end
end CommutingLifts
