module

public import OrderedGluing.Pair
public import Mathlib.Data.Finset.Max

@[expose] public section

/-!
# A maximal trajectory and its lifted word

The construction is independent of all laws, phases and tests.
Every challenge on the echo tape may be evaluated in any group.
-/

namespace OrderedPhases.Power

variable {Y X J D : Type}

namespace Stack

theorem letters_shadow [DecidableEq D] (u : X → D) (s w : Tape X) :
    letters u (shadow u s w) = letters u w := by
  induction w generalizing s with
  | nil => rfl
  | cons x w ih =>
    simp only [shadow, letters, List.map_cons, echo_label]
    exact congrArg _ (ih _)

theorem code_comp [DecidableEq D] (f : Y → X) (u : X → D) (s w : Tape Y) :
    code (fun y => u (f y)) s w = code u (letters f s) (letters f w) := by
  induction w generalizing s with
  | nil => rfl
  | cons x w ih =>
    have hb : bit (fun y => u (f y)) s x = bit u (letters f s) (label f x) := by
      cases s <;> rfl
    have ha : letters f (advance (fun y => u (f y)) s x) =
        advance u (letters f s) (label f x) := by
      rw [advance, advance, hb]
      split
      · rfl
      cases s <;> rfl
    change code _ s (x :: w) = code u (letters f s) (label f x :: letters f w)
    rw [code, code, ih, ha, hb]
    simp [letters]
    rfl

theorem eval_comp (f : Y → X) (u : X → D) (w : Tape Y) :
    eval (fun y => u (f y)) w = eval u (letters f w) := by
  rw [eval, eval, letters_comp]

end Stack

open Stack Link

def score [DecidableEq D] (u : X → D) (w : Word X) := code u [] (flat w)

theorem score_mem [DecidableEq D] {L : J → X → D} {w : Word X}
    (h : Cancels L w) (j : J) : score (L j) w ∈ paths 0 (2*w.length) := by
  have he : Stack.eval (L j) (flat w) = 1 := (eval_flat _ _).trans (h j)
  simpa only [score, List.length_nil, flat_length] using
    code_mem (L j) (Valid.start _ he)

structure Transport (K : X → Y) (w : Word X) (t : Word (Link K)) : Prop where
  size : t.length = w.length
  main : readWord (fun p => FreeGroup.of (fst p)) t = readWord FreeGroup.of w
  echo : readWord (fun p => FreeGroup.of (snd p)) t = 1

/-- An actual player attains the maximal path, so the deletion set
is nonempty. All surviving trajectories are strictly smaller. -/
theorem move [Fintype J] [Nonempty J] [DecidableEq D] (L : J → X → D)
    (w : Word X) (h : Cancels L w) :
    ∃ (j : J) (S : J → Prop) (t : Word (Link (bundle L S))),
      S j ∧ Transport (bundle L S) w t ∧ Cancels (questions L S) t ∧
      ∀ r, score (questions L S r) t < score (L j) w := by
  obtain ⟨j, _, hm⟩ := Finset.exists_max_image Finset.univ
    (fun i => score (L i) w) Finset.univ_nonempty
  let S : J → Prop := fun i => score (L i) w = score (L j) w
  let v := shadow (L j) [] (flat w)
  have hv : letters (bundle L S) (flat w) = letters (bundle L S) v := by
    apply bundle_eq L S ⟨j, rfl⟩
    intro i hi
    have hs : shadow (L i) [] (flat w) = v := shadow_same (L j) (L i) hi
    rw [← hs, letters_shadow]
  obtain ⟨t, ht, h₁, h₂⟩ := assemble _ _ hv
  have hf (u : X → D) : Stack.eval u (flat w) = readWord (fun x => FreeGroup.of (u x)) w :=
    eval_flat u w
  have hn : Valid (L j) [] (flat w) := Valid.start _ ((hf _).trans (h j))
  have he {A : Type} (u : X → A) : Stack.eval u v = 1 :=
    (eval_shadow (L j) u hn).trans (eval_nil _)
  refine ⟨j, S, t, rfl, ⟨ht, ?_, ?_⟩, ?_, ?_⟩
  · rw [← eval_flat fst]
    exact (eval_comp fst id _).trans (by rw [h₁]; exact eval_flat id w)
  · rw [← eval_flat snd]
    exact (eval_comp snd id _).trans (by rw [h₂, he])
  · rintro ⟨i, b⟩
    rw [← eval_flat]
    cases b
    · change Stack.eval (fun p => L i.val (snd p)) _ = _
      rw [eval_comp, h₂, he]
    change Stack.eval (fun p => L i.val (fst p)) _ = _
    rw [eval_comp, h₁, eval_flat, h]
  · rintro ⟨i, b⟩
    have hd : score (L i.val) w < score (L j) w :=
      lt_of_le_of_ne (hm i.val (Finset.mem_univ _)) i.property
    cases b
    · change code (fun p => L i.val (snd p)) [] (flat t) < _
      rw [code_comp, h₂]
      exact code_shadow_lt (L j) (L i.val) hd
    change code (fun p => L i.val (fst p)) [] (flat t) < _
    rw [code_comp, h₁]
    exact hd

end OrderedPhases.Power
