module
public import CommutingLifts.FusionCharactersExpansion

/-!
# A complete deletion trace computes the forest optimum independently of order
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCharacters

open Finset
open scoped Classical

namespace Forest
universe u

/-- A trace records all charged removals. Arbitrary vertex renamings
let different traces encode different elimination orders. -/
inductive Trace : {ι : Type u} → (ι → Prop) → (ι → ι → ℤ) → ℤ → Prop
  | finish {ι : Type u} (A : ι → Prop) (c : ι → ι → ℤ) (h : ∀ i, ¬A i) :
      Trace A c 0
  | remove {ι : Type u} {A : ι → Prop} {c : Option ι → Option ι → ℤ}
      {t : ι} {k d : ℤ} (h : Cheapest c k t) (tail : Trace A (reduced c k) d) :
      Trace (more A) c (k+d)
  | rename {ι κ : Type u} {A : ι → Prop} {c : ι → ι → ℤ} {d : ℤ}
      (e : κ ≃ ι) (tail : Trace A c d) :
      Trace (fun i => A (e i)) (fun i j => c (e i) (e j)) d

variable {ι κ : Type u} {A : ι → Prop} {c : ι → ι → ℤ}

theorem change_names [Fintype ι] [Fintype κ] (A : ι → Prop) (c : ι → ι → ℤ)
    (e : κ ≃ ι) {f : ι → ι} (hf : Good A f) :
    let g := fun i => e.symm (f (e i))
    Good (fun i => A (e i)) g ∧
      bill (fun i => A (e i)) (fun i j => c (e i) (e j)) g = bill A c f := by
  constructor
  · intro S hS i hi
    refine hf (fun j => S (e.symm j)) ?_ (e i) (by simpa using hi)
    intro j hj
    simpa using hS (e.symm j) hj
  · unfold bill
    rw [← Equiv.sum_comp e (fun j => if A j then c j (f j) else 0)]
    simp

theorem rename_iff [Fintype ι] [Fintype κ] (A : ι → Prop) (c : ι → ι → ℤ)
    (e : κ ≃ ι) (d : ℤ) :
    (∃ g, Good (fun i => A (e i)) g ∧
      bill (fun i => A (e i)) (fun i j => c (e i) (e j)) g ≤ d) ↔
    ∃ f, Good A f ∧ bill A c f ≤ d := by
  constructor
  · rintro ⟨g,hg,hd⟩
    have a := change_names _ (fun i j => c (e i) (e j)) e.symm hg
    simp only [Equiv.apply_symm_apply, Equiv.symm_symm] at a
    exact ⟨_,a.1,a.2.trans_le hd⟩
  · rintro ⟨f,hf,hd⟩
    have a := change_names A c e hf
    exact ⟨_,a.1,a.2.trans_le hd⟩

theorem Trace.budget {d : ℤ} (s : Trace A c d) [inst : Fintype ι] (b : ℤ) :
    (∃ f, Good A f ∧ bill A c f ≤ b) ↔ d ≤ b := by
  revert inst
  induction s generalizing b with
  | finish A c h =>
    intro inst
    have good : Good A id := fun _ k i hi => h i (k i hi).1
    have zero (f) : bill A c f = 0 := by simp [bill,h]
    exact ⟨fun ⟨f,_,hb⟩ => (zero f).symm.trans_le hb,
      fun hb => ⟨id,good,(zero id).trans_le hb⟩⟩
  | @remove ι A c t k d h _ ih =>
    intro inst
    have ft : Fintype ι := Fintype.ofInjective some (Option.some_injective ι)
    have aux [Fintype ι] : ∀ F : Fintype (Option ι),
        (∃ f, Good (more A) f ∧ @bill _ F (more A) c f ≤ b) ↔ k+d ≤ b := by
      clear ft inst
      have e := (h.budget A b).trans (ih (b-k))
      let expected := (inferInstance : Fintype (Option ι))
      intro F
      rw [Subsingleton.elim F expected]
      exact e.trans (by omega)
    exact aux inst
  | @rename ι κ A c d e _ ih =>
    intro inst
    have : Fintype ι := Fintype.ofEquiv κ e
    rw [rename_iff, ih]

theorem Trace.unique [Fintype ι] {d r : ℤ} (s : Trace A c d) (t : Trace A c r) :
    d = r := le_antisymm ((s.budget r).mp ((t.budget r).mpr le_rfl))
      ((t.budget d).mp ((s.budget d).mpr le_rfl))

end Forest

end FusionCharacters

end
end CommutingLifts
