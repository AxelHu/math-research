module
public import PriceParity.Slot

@[expose] public section

/-!
# Detecting central maps by their components

The frame remembers mutually disjoint nonlinear slots and the fact
that these suffice to test whether any linear map is central. The
complement may include an arbitrary quadratic phase.
-/

namespace PhasePrices.Parity

noncomputable section
open Finset Module Submodule

universe u

variable {K : Type u} {I J : Type*} [Field K] [Fintype I] [Fintype J] [Nonempty J]
    {U X Y Z : Type u} [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z] {L : J → I → K}

lemma small_sum {f : Phase I X} {g : Phase I Y} {T : U →ₗ[K] X × Y}
    (h : Small L f ((LinearMap.fst K X Y).comp T))
    (k : Small L g ((LinearMap.snd K X Y).comp T)) : Small L (together f g) T := by
  constructor
  intro W _ _ x v w
  rw [polar_together,polar_together,polar_together,fst_add,snd_add]
  have hh : Central f (fst (post T x)) := h.act x
  have hk : Central g (snd (post T x)) := k.act x
  rw [hh,hk,add_add_add_comm]

structure Frame (L : J → I → K) (z : Code K I) {A : Type} (f : A → Code K I) where
  atSlot : ∀ i, Slot (f i) z
  disj : ∀ i j, i ≠ j → (atSlot i).out.comp (atSlot j).ins = 0
  test : ∀ {a : Code K I} (T : a.space →ₗ[K] z.space),
    (∀ i, Small L (f i).phase ((atSlot i).out.comp T)) → Small L z.phase T

variable {A B : Type} {a b z : Code K I} {f : A → Code K I} {g : B → Code K I}

def Frame.empty (L : J → I → K) (hq : Quadratic L z.phase)
    [IsEmpty A] (f : A → Code K I) : Frame L z f where
  atSlot i := isEmptyElim i
  disj i _ _ := isEmptyElim i
  test T _ := hq.comp T

def Frame.reindex (p : Frame L z f) (e : B ≃ A) : Frame L z (f ∘ e) where
  atSlot i := p.atSlot (e i)
  disj i j h := p.disj _ _ (fun k => h (e.injective k))
  test T ht := p.test T (by
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact ht j)

def Frame.cons (f : Option A → Code K I) (p : Frame L z (fun i => f (some i))) :
    Frame L (z.sum (f none)) f where
  atSlot i := match i with
    | none => Slot.head (f none) z
    | some i => (p.atSlot i).extend (f none)
  disj i j h := by
    cases i with
    | none =>
      cases j with
      | none => exact (h rfl).elim
      | some j => rfl
    | some i =>
      cases j with
      | none =>
        apply LinearMap.ext
        intro x
        exact map_zero (p.atSlot i).out
      | some j => exact p.disj i j (fun he => h (congrArg some he))
  test T ht := small_sum (p.test ((LinearMap.fst K _ _).comp T) (fun i => ht (some i))) (ht none)


end
end PhasePrices.Parity
