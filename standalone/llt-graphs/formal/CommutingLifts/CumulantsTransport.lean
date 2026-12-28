module
public import CommutingLifts.CumulantsSubposet

/-!
# Restriction before identifying the colors, with arbitrary fiber maps
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Restrictions.System
open Chains Coordinate Matrix Degree Cochains
open scoped Classical

variable {s t n : ℕ} {I J K : Type*} [LinearOrder I] [Fintype I] [LinearOrder J] [Fintype J]
    [CommRing K] [IsDomain K] {F : System K s I} {G : System K t J}

variable (F) (E : Subposet s t)

/-- Evaluate on the subposet before pushing into the discrete term.
This keeps the factors lost under a non-injective coefficient map. -/
def view (v : F.diagram.Vec n) (l : List (Part t)) : I → Pol K s :=
  if h : Good n l then
    F.T (E.inc (l.headD ⊤)) (E.inc ⊥) ((E.order _ _).mpr bot_le) *ᵥ
      fun i => v ⟨E.cell ⟨l,h⟩,i⟩
  else 0

theorem view_read (v : F.diagram.Vec n) (l : List (Part t)) :
    F.T (E.inc ⊥) ⊥ bot_le *ᵥ F.view E v l = F.diagram.read v (l.map E.inc) := by
  by_cases h : Good n l
  · rw [view,dite_eq_left h,mulVec_mulVec,F.comp,
      F.diagram.read_good _ _ ((E.good l).mpr h)]
    change _ = F.T ((l.map E.inc).headD ⊤) ⊥ bot_le *ᵥ
      (fun i => v ⟨E.cell ⟨l,h⟩,i⟩)
    rw [E.head]
  · rw [view,dite_eq_right h,mulVec_zero,Diagram.read,dite_eq_right (mt (E.good _).mp h)]

theorem view_delta (v : F.diagram.Vec n) (l : List (Part t)) (h : Good (n+1) l) :
    F.view E (F.diagram.boundary n v) l = delta (F.view E v) l := by
  apply F.injective (E.inc ⊥) ⊥ bot_le
  let q := (F.T (E.inc ⊥) ⊥ bot_le).mulVecLin.toAddMonoidHom
  rw [F.view_read,F.diagram.boundary_good _ _ ((E.good _).mpr h),E.delta_map]
  change _ = q (delta (F.view E v) l)
  rw [← map_delta]
  exact delta_eq _ _ fun _ _ => (F.view_read E v _).symm


/-- Coordinate maps which respect restriction to the bottom of the subposet. -/
structure Transport (F : System K s I) (G : System K t J) (E : Subposet s t) where
  atPart : Part t → (I → Pol K s) →ₗ[K] (J → Pol K t)
  respect : ∀ π x, G.T π ⊥ bot_le *ᵥ atPart π x =
    atPart ⊥ (F.T (E.inc π) (E.inc ⊥) ((E.order _ _).mpr bot_le) *ᵥ x)

namespace Transport

variable {F E} (M : Transport F G E)

def apply (n : ℕ) : F.diagram.Vec n →ₗ[K] G.diagram.Vec n where
  toFun v e := M.atPart (e.1.val.headD ⊤) (fun i => v ⟨E.cell e.1,i⟩) e.2
  map_add' v w := by
    funext e
    exact congrFun (map_add (M.atPart (e.1.val.headD ⊤))
      (fun i => v ⟨E.cell e.1,i⟩) (fun i => w ⟨E.cell e.1,i⟩)) e.2
  map_smul' a v := by
    funext e
    exact congrFun (map_smul (M.atPart (e.1.val.headD ⊤))
      a (fun i => v ⟨E.cell e.1,i⟩)) e.2

theorem value (v : F.diagram.Vec n) (l : List (Part t)) :
    G.diagram.read (M.apply n v) l = M.atPart ⊥ (F.view E v l) := by
  by_cases h : Good n l
  · rw [G.diagram.read_good _ _ h,view,dite_eq_left h]
    exact M.respect (l.headD ⊤) (fun i => v ⟨E.cell ⟨l,h⟩,i⟩)
  · rw [Diagram.read,dite_eq_right h,view,dite_eq_right h,map_zero]

theorem natural (v : F.diagram.Vec n) :
    G.diagram.boundary n (M.apply n v) = M.apply (n+1) (F.diagram.boundary n v) := by
  apply G.diagram.ext
  intro l h
  rw [G.diagram.boundary_good _ _ h,M.value,F.view_delta E _ _ h]
  change _ = (M.atPart ⊥).toAddMonoidHom (delta _ _)
  rw [← map_delta]
  exact delta_eq _ _ fun t _ => M.value v t

end Transport
end Restrictions.System

end Cumulants

end
end CommutingLifts
