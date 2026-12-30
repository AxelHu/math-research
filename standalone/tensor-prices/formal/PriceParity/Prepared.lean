module
public import PriceParity.Present

@[expose] public section

/-!
# Choosing nonsplitting factors before translations

For comparisons the output shift is arbitrary. Allowing a split
after any shift during dimension induction makes the choice of
nonlinear factors independent of that later shift.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K : Type u} {I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

def Strong (L : J → I → K) (a : Code K I) : Prop :=
  ∀ t, NoSplit L (translate a.phase t)

def Presentation.prepared {x : States L} (p : Presentation x) : Prop :=
  ∀ i, Strong L (p.part i)

lemma Strong.plain {a : Code K I} (h : Strong L a) : NoSplit L a.phase := by
  have h₀ := h 0
  rwa [show translate a.phase 0 = a.phase by funext w; rw [translate,add_zero]] at h₀

lemma Presentation.prepared.join {x y : States L} {p : Presentation x} {q : Presentation y}
    (h : p.prepared) (g : q.prepared) : (p.join q).prepared := by
  rintro (i|j)
  · exact h i
  exact g j

def Code.shift (a : Code K I) (t : I → a.space) : Code K I :=
  ⟨a.space,translate a.phase t⟩

lemma code_shift (L : J → I → K) (a : Code K I) (t : I → a.space) :
    code L (a.shift t) = code L a :=
  (code_eq L _ _).mpr ⟨LinearEquiv.refl K _,t,rfl⟩

theorem prepare_code (L : J → I → K) (a : Code K I) :
    ∃ p : Presentation (code L a), p.prepared := by
  classical
  by_cases hq : Quadratic L a.phase
  · exact ⟨⟨a,hq,Empty,Empty.elim,fun i => i.elim,by simp⟩,fun i : Empty => i.elim⟩
  by_cases h : Strong L a
  · exact ⟨⟨blank K I,quadratic_trivial L,Unit,fun _ => a,fun _ => ⟨h.plain,hq⟩,by
      rw [Fintype.sum_unique]
      exact (code_left L a).symm⟩,fun _ => h⟩
  unfold Strong NoSplit at h
  push Not at h
  obtain ⟨t,P,Q,hc,he,hp,hq'⟩ := h
  have h₁ : finrank K ((a.shift t).restrict P).space < finrank K a.space := proper_piece (X := a.space) hc hq'
  have h₂ : finrank K ((a.shift t).restrict Q).space < finrank K a.space := proper_piece (X := a.space) hc.symm hp
  obtain ⟨p,h₃⟩ := prepare_code L ((a.shift t).restrict P)
  obtain ⟨q,h₄⟩ := prepare_code L ((a.shift t).restrict Q)
  have hh : code L ((a.shift t).restrict P) + code L ((a.shift t).restrict Q) = code L a :=
    ((code_eq L _ _).mpr he).trans (code_shift L a t)
  rw [← hh]
  exact ⟨p.join q,h₃.join h₄⟩
termination_by finrank K a.space

theorem prepare (x : States L) : ∃ p : Presentation x, p.prepared := by
  induction x using state_induction with
  | h a => exact prepare_code L a


theorem present (x : States L) : Nonempty (Presentation x) := by
  obtain ⟨p,_⟩ := prepare x
  exact ⟨p⟩

end
end PhasePrices.Parity
