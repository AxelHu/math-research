module
public import CommutingLifts.CumulantsPolynomialResolution

/-!
# The first differential and two-block factorizations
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

open ChainWeight

theorem coarser_cut {π : Part s} (h : π ≠ ⊤) :
    ∃ η : Part s, blocks η = 2 ∧ π ≤ η := by
  refine ⟨cut π,?_,fun a b hab => cut_eq.mpr (by rw [key_eq.mpr hab])⟩
  have hlo := many_blocks (proper h)
  let f := fun i => key π i = key π none
  have hhi : blocks (cut π) ≤ 2 := by
    rw [blocks,show cut π = Setoid.ker f from rfl,Fintype.card_congr (Setoid.quotientKerEquivRange f),← Fintype.card_prop]
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  omega

def root (s : ℕ) : Cell (Part s) 1 := ⟨[⊤],by simp [Good]⟩

theorem unique_root (l : Cell (Part s) 1) : l = root s := by
  obtain ⟨p,h⟩ := List.length_eq_one_iff.mp l.property.1
  have hp := l.property.2.2
  rw [h,List.mem_singleton] at hp
  exact Subtype.ext (h.trans (by rw [← hp]; rfl))

def pairCell (π : Part s) (h : π ≠ ⊤) : Cell (Part s) 2 :=
  ⟨[π,⊤],by simp [Good,lt_top_iff_ne_top.mpr h]⟩

theorem pair_form (l : Cell (Part s) 2) :
    ∃ (π : Part s) (h : π ≠ ⊤), l = pairCell π h := by
  obtain ⟨p,q,h⟩ := List.length_eq_two.mp l.property.1
  have ht := l.property.2.1
  have he := l.property.2.2
  rw [h] at ht he
  have hpq := (List.pairwise_cons.mp ht).1 q List.mem_cons_self
  have hp := ne_top_of_lt (hpq.trans_le le_top)
  have hq : ⊤ = q := List.mem_singleton.mp ((List.mem_cons.mp he).resolve_left hp.symm)
  subst q
  exact ⟨p,hp,Subtype.ext h⟩

def readAt (l : Cell (Part s) n) : F.diagram.Vec n →ₗ[Pol K s] I → Pol K s :=
  LinearMap.pi fun j => LinearMap.proj ⟨l,j⟩

def writeAt (l : Cell (Part s) n) : (I → Pol K s) →ₗ[Pol K s] F.diagram.Vec n :=
  LinearMap.pi fun x => if x.1 = l then LinearMap.proj (ι := I) x.2 else 0

theorem expand (v : F.diagram.Vec n) :
    ∑ l, F.writeAt l (F.readAt l v) = v := by
  funext x
  rw [Finset.sum_apply]
  rw [Finset.sum_eq_single_of_mem x.1 (Finset.mem_univ _)]
  · rw [writeAt,LinearMap.pi_apply,ite_eq_left rfl]
    rfl
  · intro l _ h
    rw [writeAt,LinearMap.pi_apply,ite_eq_right h.symm,LinearMap.zero_apply]

theorem restriction (v : F.diagram.Vec 1) (π : Part s) (h : π ≠ ⊤) :
    F.readAt (pairCell π h) (F.diagram.boundary 1 v) =
      (F.T ⊤ π le_top) *ᵥ (F.readAt (root s) v) := by
  have he := F.diagram.boundary_good v [π,⊤] (pairCell π h).property
  have hn : F.diagram.read v [π] = 0 := by
    by_contra hv
    exact h (List.mem_singleton.mp (F.diagram.support _ _ hv).2.2).symm
  rw [F.diagram.read_good _ [π,⊤] (pairCell π h).property,delta,delta,delta,sub_zero,
    hn,sub_zero,F.diagram.read_good _ [⊤] (root s).property] at he
  apply F.injective π ⊥ bot_le
  rw [mulVec_mulVec,F.comp]
  exact he

end Restrictions.System

end Cumulants

end
end CommutingLifts
