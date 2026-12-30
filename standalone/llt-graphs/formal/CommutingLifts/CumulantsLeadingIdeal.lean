module
public import CommutingLifts.CumulantsTailAdjust

/-!
# Leading coefficients of relations belong to the diagonal cut ideal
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


/-- The graph ideal, first in terms of diagonal entries. -/
def cutIdeal : Ideal (Pol K s) :=
  Ideal.span {r | ∃ η : Part s, blocks η = 2 ∧ F.T ⊤ η le_top i i = r}

omit [IsDomain K] in
theorem diag_product (b a c : Part s) (h : a ≤ b) (g : c ≤ a) :
    F.T b c (g.trans h) i i = F.T a c g i i * F.T b a h i i := by
  rw [← F.comp b a c h g]
  exact RowMatrix.leading _ _ (F.lower a c g) i i (fun _ hk => F.lower b a h hk)

omit [IsDomain K] in
theorem diag_in (π : Part s) (h : π ≠ ⊤) : F.T ⊤ π le_top i i ∈ F.cutIdeal i := by
  obtain ⟨η,hη,hp⟩ := coarser_cut h
  rw [F.diag_product i ⊤ η π le_top hp]
  exact (F.cutIdeal i).mul_mem_left _ (Ideal.subset_span ⟨η,hη,rfl⟩)

theorem write_small (l : Cell (Part s) n) (y : I → Pol K s)
    (hy : ∀ j ≤ i, y j = 0) (t : Cell (Part s) n) (j : I) (hj : j ≤ i) :
    F.writeAt l y ⟨t,j⟩ = 0 := by
  change (if t = l then LinearMap.proj (R := Pol K s) (φ := fun _ : I => Pol K s) j else 0) y = 0
  split
  · exact hy j hj
  · rfl

theorem eval_pair (b : Covector (Pol K s) F.diagram.Vec 1)
    (hb : ∀ v, b ((F.tailMap i).app 2 v) = 0) (π : Part s) (hπ : π ≠ ⊤) :
    b (F.writeAt (pairCell π hπ) ((F.T ⊤ π le_top).col i)) ∈ F.cutIdeal i := by
  let r := F.T ⊤ π le_top i i
  let y := (F.T ⊤ π le_top).col i - r • Pi.single i 1
  have hy (j : I) (hj : j ≤ i) : y j = 0 := by
    change F.T ⊤ π le_top j i - r * (Pi.single i 1 : I → Pol K s) j = 0
    rcases hj.eq_or_lt with rfl|hl
    · rw [Pi.single_eq_same,mul_one,sub_self]
    · rw [F.lower _ _ _ hl,Pi.single_eq_of_ne hl.ne,mul_zero,sub_self]
  let l := pairCell π hπ
  have h' := hb (F.tailRead i 2 (F.writeAt l y))
  rw [F.tail_image i _ (F.write_small i l y hy)] at h'
  unfold y at h'
  rw [map_sub,map_sub,sub_eq_zero,map_smul,map_smul,smul_eq_mul] at h'
  rw [h']
  exact (F.cutIdeal i).mul_mem_right _ (F.diag_in i π hπ)

/-- A leading relation is already a relation in the diagonal graph ideal. -/
theorem leading_relation {a : Forms K s I} (ha : Prefix i a) (hr : a ∈ F.relations) :
    a (Pi.single i 1) ∈ F.cutIdeal i := by
  obtain ⟨b,hb,hz⟩ := F.adjust i ha hr
  let v := F.insert (Pi.single i 1)
  rw [← F.read_insert (Pi.single i 1),← hb,← F.expand (F.diagram.boundary 1 v),map_sum]
  apply Submodule.sum_mem
  intro l _
  obtain ⟨π,hπ,rfl⟩ := pair_form l
  rw [F.restriction,F.read_insert,mulVec_single_one]
  exact F.eval_pair i b hz π hπ

end Restrictions.System

end Cumulants

end
end CommutingLifts
