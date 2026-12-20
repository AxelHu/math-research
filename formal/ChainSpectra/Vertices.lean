import ChainSpectra.Gluing
import ChainSpectra.Ordinal

/-! The last surviving vertices carry a possibly sparser order. -/

open Set Order
namespace ChainSpectra

universe u

variable {I : Type*} [PartialOrder I] {a : Ordinal.{u}}

def vertices (I : Type*) [PartialOrder I] (a : Ordinal.{u}) :=
  {x : I | {x} ∈ tower (chains I) a}

def edge (a : Ordinal.{u}) (x y : I) : Prop :=
  x ≤ y ∧ {x,y} ∈ tower (chains I) a

theorem hereditary_level (I : Type*) [PartialOrder I] (a : Ordinal.{u}) :
    Hereditary (tower (chains I) a) :=
  (hereditary_compatible _).tower (closed_compatible _) a

theorem last_finite (he : tower (chains I) (succ a) = ∅) :
    (tower (chains I) a).Finite := by
  by_contra hi
  obtain ⟨x,_,hd⟩ := Set.Infinite.exists_accPt_of_subset_isCompact hi
    (tower_closed (closed_compatible _) a).isCompact Subset.rfl
  rw [tower_succ (closed_compatible _)] at he
  exact (show x ∈ (∅ : Set (Set I)) from he ▸ (show x ∈ derivedSet _ from hd))

theorem vertices_finite (he : tower (chains I) (succ a) = ∅) :
    (vertices I a).Finite :=
  (last_finite he).preimage (fun _ _ _ _ h => singleton_injective h)

theorem edge_refl {x : I} (hx : x ∈ vertices I a) : edge a x x :=
  ⟨le_rfl,by rwa [insert_eq_of_mem (mem_singleton x)]⟩

theorem edge_antisymm {x y : I} (h : edge a x y) (g : edge a y x) : x = y :=
  le_antisymm h.1 g.1

theorem edge_trans (he : tower (chains I) (succ a) = ∅) {x y z : I}
    (h : edge a x y) (g : edge a y z) : edge a x z := by
  have hs := last_splice he h.2 g.2 (show y ∈ ({x,y} : Set I) from .inr rfl) (.inl rfl)
  refine ⟨le_trans h.1 g.1,hereditary_level I a hs (insert_subset ?_ (singleton_subset_iff.mpr ?_))⟩
  · exact .inl ⟨h.1,.inl rfl⟩
  · by_cases hz : z ≤ y
    · exact .inl ⟨hz,.inr (le_antisymm hz g.1)⟩
    · exact .inr ⟨hz,.inr rfl⟩

end ChainSpectra
