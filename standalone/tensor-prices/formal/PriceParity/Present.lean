module
public import PriceParity.Charge

@[expose] public section

/-!
# Decomposing a finite alphabet

Induction on the dimension produces a single quadratic remainder
and a finite family of nonsplitting nonlinear phases. No uniqueness
or classification hypothesis is involved.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K : Type u} {I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

lemma quadratic_trivial (L : J → I → K) : Quadratic L (blank K I).phase := by
  constructor
  intro W _ _ x
  have hx : x = 0 := by
    apply Subtype.ext
    funext w i
    exact funext fun j : Fin 0 => Fin.elim0 j
  rw [hx,map_zero]
  exact central_zero _

lemma Quadratic.join {f : Phase I X} {g : Phase I Y}
    (hf : Quadratic L f) (hg : Quadratic L g) : Quadratic L (together f g) := by
  constructor
  intro W _ _ x u v
  rw [post_one,polar_together,polar_together,polar_together,fst_add,snd_add,
    hf.central (fst x),hg.central (snd x),add_add_add_comm]

def Nonlinear (L : J → I → K) (a : Code K I) : Prop :=
  NoSplit L a.phase ∧ ¬ Quadratic L a.phase

structure Presentation (x : States L) where
  quad : Code K I
  hq : Quadratic L quad.phase
  indices : Type
  [indexFinite : Fintype indices]
  part : indices → Code K I
  atom : ∀ i, Nonlinear L (part i)
  total : x = code L quad + ∑ i, code L (part i)

attribute [instance] Presentation.indexFinite

def Presentation.join {x y : States L} (p : Presentation x) (q : Presentation y) :
    Presentation (x+y) where
  quad := p.quad.sum q.quad
  hq := p.hq.join q.hq
  indices := p.indices ⊕ q.indices
  part := Sum.elim p.part q.part
  atom i := by cases i with
    | inl i => exact p.atom i
    | inr i => exact q.atom i
  total := by
    rw [Fintype.sum_sum_type,← code_sum]
    exact (congrArg₂ (·+·) p.total q.total).trans (add_add_add_comm ..)

def Code.restrict (a : Code K I) (P : Submodule K a.space) : Code K I :=
  ⟨P,restrictPhase a.phase P⟩

omit [Fintype I] [Fintype J] [Nonempty J] in
lemma proper_piece [FiniteDimensional K X] {P Q : Submodule K X} (h : IsCompl P Q)
    (hn : Q ≠ ⊥) : finrank K P < finrank K X := by
  apply Submodule.finrank_lt
  intro he
  have hd := h.disjoint
  rw [he] at hd
  exact hn (bot_unique (hd le_top le_rfl))


end
end PhasePrices.Parity
