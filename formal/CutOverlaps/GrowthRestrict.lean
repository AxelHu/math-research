import CutOverlaps.GrowthGerm
import Mathlib.Topology.Connected.LocallyConnected

/-! A smaller exterior for the same inner maps and presentation.
The word, product and point laws on the core are unchanged. -/

noncomputable section
open Set Metric
namespace CutOverlaps.Growth
open Components

variable {A : Type*} {g : A → ℂ → ℂ} {I J U : Set ℂ}

theorem Quotients.mono (h : Quotients g J) (sub : U ⊆ J) : Quotients g U := by
  intro i
  obtain ⟨P,Q,valid⟩ := h i
  exact ⟨P,Q,fun _ hit => valid _ (sub hit)⟩

theorem restrict (r : RegularSystem g I J) (compact : IsCompact U)
    (inside : I ⊆ interior U) (sub : U ⊆ J) : RegularSystem g I U where
  compact := compact
  inside := inside
  forward i _ h := r.forward i (sub h)
  strict i x hx y hy := r.strict i x (sub hx) y (sub hy)
  injective i := (r.injective i).mono sub
  regular i x hx := r.regular i x (sub hx)

theorem Germs.enclosure (h : Germs g I) (r : RegularSystem g I J)
    (compact : IsCompact I) (conn : IsPreconnected I) :
    ∃ V, RegularSystem g I V ∧ Quotients g V := by
  have one := h
  obtain ⟨x,hx,_⟩ := one
  let W := connectedComponentIn (interior J) x
  have inside : I ⊆ W := conn.subset_connectedComponentIn hx r.inside
  have sub : W ⊆ J := (connectedComponentIn_subset _ _).trans interior_subset
  have op : IsOpen W := isOpen_interior.connectedComponentIn
  have quot := extend r op isPreconnected_connectedComponentIn sub inside h
  obtain ⟨δ,pos,wide⟩ := compact.exists_cthickening_subset_open op inside
  exact ⟨_,restrict r compact.cthickening
    ((self_subset_thickening pos I).trans (thickening_subset_interior_cthickening _ _))
    (wide.trans sub),quot.mono wide⟩

end CutOverlaps.Growth
