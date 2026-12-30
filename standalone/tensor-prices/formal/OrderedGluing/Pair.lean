module

public import OrderedGluing.Paths

@[expose] public section

/-!
# The deterministic support of a gluing

Two challenges may be paired precisely when they give identical
questions to every player selected for deletion. We keep the whole
pair, even when the surviving players cannot distinguish it.
-/

namespace OrderedPhases.Power

variable {X J D A : Type}

/-- All allowed pairs, retaining the full challenges. -/
abbrev Link (K : X → A) := {p : X × X // K p.1 = K p.2}

namespace Link

def fst {K : X → A} (p : Link K) := p.val.1
def snd {K : X → A} (p : Link K) := p.val.2

def bundle (L : J → X → D) (S : J → Prop) (x : X) (j : Subtype S) := L j.val x

abbrev Rest (S : J → Prop) := {j : J // ¬ S j} × Bool

def questions (L : J → X → D) (S : J → Prop) (r : Rest S)
    (p : Link (bundle L S)) : D := L r.1.val (if r.2 then fst p else snd p)

end Link

namespace Stack

def flat : Word X → Tape X
  | [] => []
  | (x,y) :: w => (x,true) :: (y,false) :: flat w

theorem flat_length (w : Word X) : (flat w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons a w ih => simp [flat, ih, Nat.mul_add]

theorem eval_flat (u : X → D) (w : Word X) :
    eval u (flat w) = readWord (fun x => FreeGroup.of (u x)) w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨x,y⟩ := a
    rw [flat, eval_cons, eval_cons, ih, ← mul_assoc]
    rfl

theorem letters_comp {Y : Type} (f : Y → X) (u : X → D) (w : Tape Y) :
    letters (fun y => u (f y)) w = letters u (letters f w) := by
  simp [letters, List.map_map, Function.comp_def, label]

open Link

theorem bundle_eq (L : J → X → D) (S : J → Prop) (hs : ∃ j, S j)
    {w v : Tape X} (h : ∀ j, S j → letters (L j) w = letters (L j) v) :
    letters (bundle L S) w = letters (bundle L S) v := by
  obtain ⟨j, hj⟩ := hs
  induction w generalizing v with
  | nil =>
    have hv := h j hj
    simp [letters] at hv
    rw [hv]
  | cons a w ih =>
    cases v with
    | nil => simpa [letters] using h j hj
    | cons b v =>
      simp only [letters, List.map_cons, List.cons.injEq] at h ⊢
      have eq_sign := congrArg Prod.snd (h j hj).1
      refine ⟨Prod.ext ?_ eq_sign, ih (fun i hi => (h i hi).2)⟩
      funext i
      exact congrArg Prod.fst (h i.val i.property).1

/-- Reassemble consecutive positive and negative letters as rows of
the original word type. -/
theorem assemble (K : X → A) (w : Word X) {v : Tape X}
    (h : letters K (flat w) = letters K v) :
    ∃ t : Word (Link K), t.length = w.length ∧ letters fst (flat t) = flat w ∧
      letters snd (flat t) = v := by
  induction w generalizing v with
  | nil =>
    simp [letters, flat] at h
    exact ⟨[], rfl, rfl, h.symm⟩
  | cons a w ih =>
    obtain ⟨x,y⟩ := a
    cases v with
    | nil => simp [flat, letters] at h
    | cons b v =>
      cases v with
      | nil => simp [flat, letters] at h
      | cons c v =>
        obtain ⟨z, i⟩ := b
        obtain ⟨t, j⟩ := c
        simp only [flat, letters, List.map_cons, List.cons.injEq, label, Prod.mk.injEq] at h
        obtain ⟨⟨hx, rfl⟩, ⟨hy, rfl⟩, hv⟩ := h
        obtain ⟨l, hl, he, hf⟩ := ih hv
        let a' : Link K := ⟨(x,z),hx⟩
        let b' : Link K := ⟨(y,t),hy⟩
        refine ⟨(a',b') :: l, by simp [hl], ?_, ?_⟩
        · rw [flat, flat]
          exact congrArg (fun s => (x,true) :: (y,false) :: s) he
        · rw [flat]
          exact congrArg (fun s => (z,true) :: (t,false) :: s) hf

end Stack

end OrderedPhases.Power
