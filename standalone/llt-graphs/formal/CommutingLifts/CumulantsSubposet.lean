module
public import CommutingLifts.CumulantsSlice
public import CommutingLifts.CumulantsConnecting

/-!
# Transport of strict relative chains along a top-preserving order embedding
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Restrictions
open Chains
open scoped Classical

variable {s t n : ℕ}

/-- View a smaller lattice of partitions inside the original one. -/
structure Subposet (s t : ℕ) where
  inc : Part t → Part s
  top : inc ⊤ = ⊤
  order : ∀ a b, inc a ≤ inc b ↔ a ≤ b

namespace Subposet
variable (E : Subposet s t)

def same (s : ℕ) : Subposet s s := ⟨id,rfl,fun _ _ => Iff.rfl⟩

theorem injective : Function.Injective E.inc := by
  intro a b h
  exact le_antisymm ((E.order _ _).mp h.le) ((E.order _ _).mp h.ge)

theorem lt (a b : Part t) : E.inc a < E.inc b ↔ a < b := by
  simp only [lt_iff_le_not_ge,E.order]

theorem head (l : List (Part t)) : (l.map E.inc).headD ⊤ = E.inc (l.headD ⊤) := by
  cases l with
  | nil => exact E.top.symm
  | cons => rfl

theorem good (l : List (Part t)) : Good n (l.map E.inc) ↔ Good n l := by
  have hm : ⊤ ∈ l.map E.inc ↔ ⊤ ∈ l := by
    rw [List.mem_map]
    constructor
    · rintro ⟨a,ha,h⟩
      rwa [← E.injective (h.trans E.top.symm)]
    · exact fun h => ⟨⊤,h,E.top⟩
  simp only [Good,List.length_map,List.pairwise_map,E.lt,hm]

def cell (l : Cell (Part t) n) : Cell (Part s) n :=
  ⟨l.val.map E.inc,(E.good _).mpr l.property⟩

theorem cell_inj : Function.Injective (E.cell (n := n)) := by
  intro a b h
  exact Subtype.ext (List.map_injective_iff.mpr E.injective (congrArg Subtype.val h))

theorem lift_cell {l : Cell (Part s) n}
    (h : ∀ x ∈ l.val, ∃ y, E.inc y = x) : ∃ k, E.cell k = l := by
  have aux (m : List (Part s)) (hm : ∀ x ∈ m, ∃ y, E.inc y = x) :
      ∃ k : List (Part t), k.map E.inc = m := by
    induction m with
    | nil => exact ⟨[],rfl⟩
    | cons a m ih =>
      obtain ⟨u,hu⟩ := hm a List.mem_cons_self
      obtain ⟨k,hk⟩ := ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))
      exact ⟨u :: k,by rw [List.map_cons,hu,hk]⟩
  obtain ⟨k,hk⟩ := aux _ h
  exact ⟨⟨k,(E.good _).mp (by rw [hk]; exact l.property)⟩,Subtype.ext hk⟩

theorem delta_map {M : Type*} [AddCommGroup M] (x : List (Part s) → M) (l : List (Part t)) :
    delta x (l.map E.inc) = delta (fun p => x (p.map E.inc)) l := by
  induction l generalizing x with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,delta,delta,ih (fun k => x (E.inc a :: k))]
    rfl

end Subposet
end Restrictions

end Cumulants

end
end CommutingLifts
