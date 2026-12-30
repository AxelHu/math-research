import Mathlib.GroupTheory.FreeGroup.Basic
import CayleyGame.Sweep
import CayleyGame.Tree
import Mathlib.Data.Fintype.Sum

/-!
# Rows and configurations of the full permutation table

A configuration is a map on rows obtained by postcomposing a
player with a map on labels. We retain the marked letter until
the last step, so rank here counts *all* blocks.
-/

noncomputable section
namespace PrimeObstruction.Symmetric

open Sum Equiv

variable {X Y Z : Type*}

def player (σ : X ≃ Y) : X ⊕ Y → Y := Sum.elim σ id

def Good (p : X ⊕ Y → Y) : Prop := ∃ σ : X ≃ Y, ∀ x, p (inl x) = p (inr (σ x))

lemma good_player (σ : X ≃ Y) : Good (player σ) := ⟨σ, fun _ => rfl⟩

lemma Good.map {p : X ⊕ Y → Y} (h : Good p) (f : Y → Y) : Good (f ∘ p) := by
  obtain ⟨σ, hσ⟩ := h
  exact ⟨σ, fun x => congrArg f (hσ x)⟩

abbrev Fix (b : X) := MulAction.stabilizer (Perm X) b

lemma fix_apply {b : X} (g : Fix b) : g.val b = b := g.property

def turn {b : X} (g : Fix b) : X ⊕ Y → X ⊕ Y := Sum.map g.val.symm id

def act {b : X} (g : Fix b) := FreeGroup.map (turn (Y := Y) g)

def reset (τ : X ≃ Y) := FreeGroup.map (inr (α := X) ∘ player τ)

@[simp] lemma act_one {b : X} (w : FreeGroup (X ⊕ Y)) : act (1 : Fix b) w = w := by
  have hh : turn (Y := Y) (1 : Fix b) = id := by funext x; cases x <;> rfl
  rw [act, hh]
  simp

lemma act_mul {b : X} (g h : Fix b) (w : FreeGroup (X ⊕ Y)) :
    act g (act h w) = act (h*g) w := by
  have hh : turn (Y := Y) g ∘ turn h = turn (h*g) := by funext x; cases x <;> rfl
  rw [act, act, FreeGroup.map.comp, hh]
  rfl

lemma act_reset {b : X} (g : Fix b) (τ : X ≃ Y) (w : FreeGroup (X ⊕ Y)) :
    act g (reset τ w) = reset τ w := by
  have hh : turn g ∘ (inr (α := X) ∘ player τ) = inr ∘ player τ := rfl
  rw [act, reset, FreeGroup.map.comp, hh]

lemma reset_eq {p : X ⊕ Y → Y} {σ : X ≃ Y}
    (hσ : ∀ x, p (inl x) = p (inr (σ x))) (w : FreeGroup (X ⊕ Y)) :
    FreeGroup.map p (reset σ w) = FreeGroup.map p w := by
  have he : p ∘ (inr ∘ player σ) = p := by
    funext x
    cases x with
    | inl x => exact (hσ x).symm
    | inr y => rfl
  rw [reset, FreeGroup.map.comp, he]

lemma swap_labels [DecidableEq Y] (f : Y → Z) {y z : Y} (he : f y = f z) (a : Y) :
    f (swap y z a) = f a := by
  by_cases hy : a = y
  · rw [hy, swap_apply_left, he]
  by_cases hz : a = z
  · rw [hz, swap_apply_right, he]
  rw [swap_apply_of_ne_of_ne hy hz]

/-- Two assignments with the same mark differ by a permutation
of the left side fixing the distinguished letter. -/
lemma match_reset (b : X) {p : X ⊕ Y → Y} (hp : Good p)
    (τ : X ≃ Y) (ht : p (inl b) = p (inr (τ b))) :
    ∃ g : Fix b, ∀ w, FreeGroup.map p (act g w) = FreeGroup.map p (reset τ w) := by
  classical
  obtain ⟨σ, hσ⟩ := hp
  let t := swap (τ b) (σ b)
  let a : Perm X := τ.trans (t.trans σ.symm)
  have ha : a b = b := by simp [a, t]
  let g : Fix b := ⟨a.symm, show a.symm b = b from a.symm_apply_eq.mpr ha.symm⟩
  refine ⟨g, fun w => ?_⟩
  have he : p ∘ turn g = p ∘ (inr ∘ player τ) := by
    funext x
    cases x with
    | inr y => rfl
    | inl x =>
      change p (inl (a x)) = p (inr (τ x))
      rw [hσ]
      have e : σ (a x) = t (τ x) := by simp [a]
      rw [e]
      exact swap_labels (fun y => p (inr y)) (ht.symm.trans (hσ b)) _
  rw [act, reset, FreeGroup.map.comp, FreeGroup.map.comp, he]

lemma card_fix [Fintype X] (b : X) [Fintype (Fix b)] :
    Fintype.card (Fix b) = (Fintype.card X - 1).factorial := by
  classical
  have h (g : Perm X) : (∀ a : X, ¬ a ≠ b → g a = a) ↔ g ∈ Fix b := by
    change _ ↔ g b = b
    simp
  let e : Perm {x : X // x ≠ b} ≃ Fix b :=
    (Perm.subtypeEquivSubtypePerm (fun x => x ≠ b)).trans (Equiv.subtypeEquivRight h)
  rw [← Fintype.card_congr e, Fintype.card_perm, Fintype.card_subtype_compl (fun x => x = b)]
  simp

end PrimeObstruction.Symmetric
