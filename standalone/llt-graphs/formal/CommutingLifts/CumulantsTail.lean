module
public import CommutingLifts.CumulantsCutAction

/-!
# The final segments are themselves exact triangular systems
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Restrictions.System
open Chains Coordinate Matrix Cochains Coordinate.PowerBox
open scoped Classical

variable {s k n N : ℕ} {I K : Type*} [LinearOrder I] [Fintype I]
    [CommRing K] [IsDomain K] (F : System K s I)
attribute [local instance] ChainWeight.partType ChainWeight.cellType

attribute [local instance] slots projective

variable (i : I)


/-- The final segment strictly past the chosen coordinate. -/
abbrev Later (i : I) := {j : I // i < j}

def tail : System K s (Later i) where
  T b a h := (F.T b a h).submatrix Subtype.val Subtype.val
  unit a := by
    let _ : DecidableEq (Later i) := LinearOrder.toDecidableEq
    rw [F.unit,submatrix_one _ Subtype.val_injective]
  comp b a c h g := by
    apply Matrix.ext
    intro x y
    rw [← F.comp b a c h g,submatrix_apply,Matrix.mul_apply,Matrix.mul_apply]
    let f := fun z => F.T a c g x.val z * F.T b a h z y.val
    have he := Fintype.sum_subtype_add_sum_subtype (i < ·) f
    have hz : ∑ z : {j : I // ¬ i < j}, f z.val = 0 := by
      apply Finset.sum_eq_zero
      intro z _
      have ht := lt_of_le_of_lt (le_of_not_gt z.property) y.property
      exact (congrArg (F.T a c g x.val z.val * ·) (F.lower b a h ht)).trans (mul_zero _)
    rw [hz,add_zero] at he
    exact he
  lower b a h := fun _ _ hxy => F.lower b a h hxy
  diag b a h j := F.diag b a h j.val

def tailEmbedding :
    (Later i → Pol K s) →ₗ[Pol K s] I → Pol K s :=
  LinearMap.pi fun j => if h : i < j then LinearMap.proj ⟨j,h⟩ else 0

omit [IsDomain K] [Fintype I] in
theorem tail_at (v : Later i → Pol K s) {j : I} (h : i < j) :
    tailEmbedding i v j = v ⟨j,h⟩ := by
  rw [tailEmbedding,LinearMap.pi_apply,dite_eq_left h,LinearMap.proj_apply]

omit [IsDomain K] [Fintype I] in
theorem tail_before (v : Later i → Pol K s) {j : I} (h : j ≤ i) :
    tailEmbedding i v j = 0 := by
  rw [tailEmbedding,LinearMap.pi_apply,dite_eq_right (not_lt_of_ge h),LinearMap.zero_apply]

omit [IsDomain K] in
theorem tail_commutes (b a : Part s) (h : a ≤ b) (v : Later i → Pol K s) :
    F.T b a h *ᵥ tailEmbedding i v = tailEmbedding i ((F.tail i).T b a h *ᵥ v) := by
  funext x
  let f := fun z => F.T b a h x z * tailEmbedding i v z
  have he := Fintype.sum_subtype_add_sum_subtype (i < ·) f
  have hz : ∑ z : {j : I // ¬ i < j}, f z.val = 0 := by
    apply Finset.sum_eq_zero
    intro z _
    exact (congrArg (F.T b a h x z.val * ·)
      (tail_before i v (le_of_not_gt z.property))).trans (mul_zero _)
  rw [hz,add_zero] at he
  change ∑ z, f z = _
  rw [← he]
  by_cases hx : i < x
  · rw [tail_at _ _ hx]
    exact Finset.sum_congr rfl (fun z _ => congrArg (F.T b a h x z.val * ·)
      (tail_at i v z.property))
  · rw [tail_before _ _ (le_of_not_gt hx)]
    apply Finset.sum_eq_zero
    intro z _
    have ht := lt_of_le_of_lt (le_of_not_gt hx) z.property
    exact (congrArg (· * tailEmbedding i v z.val) (F.lower b a h ht)).trans (zero_mul _)

def tailMap : Morph (F.tail i).diagram.complex F.diagram.complex where
  app _ := LinearMap.pi fun e =>
    (LinearMap.proj (ι := I) e.2).comp
      ((tailEmbedding i).comp ((F.tail i).readAt e.1))
  sq _ v := (F.tail i).chain_map F (B := fun _ => (tailEmbedding i).toAddMonoidHom)
      (fun π x => F.tail_commutes i π ⊥ bot_le x) v

def tailRead (n : ℕ) : F.diagram.Vec n →ₗ[Pol K s] (F.tail i).diagram.Vec n :=
  LinearMap.pi fun e => LinearMap.proj ⟨e.1,(show Later i from e.2).val⟩

theorem tailRead_map (v : (F.tail i).diagram.Vec n) :
    F.tailRead i n ((F.tailMap i).app n v) = v := by
  funext e
  exact tail_at i ((F.tail i).readAt e.1 v) (show Later i from e.2).property

theorem tail_image (v : F.diagram.Vec n)
    (hv : ∀ (l : Cell (Part s) n) (j : I), j ≤ i → v ⟨l,j⟩ = 0) :
    (F.tailMap i).app n (F.tailRead i n v) = v := by
  funext e
  let j : I := e.2
  by_cases hj : i < j
  · exact tail_at i ((F.tail i).readAt e.1 (F.tailRead i n v)) hj
  · exact (tail_before i ((F.tail i).readAt e.1 (F.tailRead i n v))
      (le_of_not_gt hj)).trans (hv e.1 j (le_of_not_gt hj)).symm

end Restrictions.System

end Cumulants

end
end CommutingLifts
