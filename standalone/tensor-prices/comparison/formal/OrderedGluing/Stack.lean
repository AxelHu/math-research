module

public import OrderedPhases.Words

@[expose] public section

/-!
# Signed stacks for gluing

A stack stores the inverse of each unmatched input, with the most
recent one on top. The actual challenge is retained, even when the
player can only see its image under a question map.
-/

namespace OrderedPhases.Power.Stack

abbrev Letter (X : Type*) := X × Bool
abbrev Tape (X : Type*) := List (Letter X)

variable {X D E : Type*}

def label (u : X → D) (x : Letter X) : Letter D := (u x.1, x.2)
def flip (x : Letter X) : Letter X := (x.1, !x.2)
def letters (u : X → D) (w : Tape X) : Tape D := w.map (label u)
def eval (u : X → D) (w : Tape X) : FreeGroup D := FreeGroup.mk (letters u w)

theorem eval_nil (u : X → D) : eval u [] = 1 := rfl

theorem eval_cons (u : X → D) (x : Letter X) (s : Tape X) :
    eval u (x :: s) = FreeGroup.mk [label u x] * eval u s := by
  rw [eval, eval, FreeGroup.mul_mk]
  rfl

theorem eval_flip (u : X → D) (x : Letter X) :
    FreeGroup.mk [label u (flip x)] = (FreeGroup.mk [label u x])⁻¹ := by
  rw [FreeGroup.inv_mk]
  rfl

variable [DecidableEq D] (u : X → D)

/-- A true bit is a push. -/
def bit (s : Tape X) (x : Letter X) : Bool :=
  match s with
  | [] => true
  | a :: _ => if label u a = label u x then false else true

def advance (s : Tape X) (x : Letter X) : Tape X :=
  if bit u s x then flip x :: s else s.tail

/-- On a pop, repeat the stored challenge with its current sign. -/
def echo (s : Tape X) (x : Letter X) : Letter X :=
  if bit u s x then x else s.headD x

theorem push (s : Tape X) (x : Letter X) (h : bit u s x = true) :
    advance u s x = flip x :: s ∧ echo u s x = x := by
  simp [advance, echo, h]

theorem pop (s : Tape X) (x : Letter X) (h : bit u s x = false) :
    ∃ a t, s = a :: t ∧ label u a = label u x ∧ advance u s x = t ∧ echo u s x = a := by
  cases s with
  | nil => simp [bit] at h
  | cons a t =>
    refine ⟨a, t, rfl, ?_, by simp [advance, h], by simp [echo, h]⟩
    simpa [bit] using h

theorem echo_label (s : Tape X) (x : Letter X) : label u (echo u s x) = label u x := by
  cases h : bit u s x with
  | false =>
    obtain ⟨a, t, _, he, _, ha⟩ := pop u s x h
    rwa [ha]
  | true => rw [(push u s x h).2]

/-- The unread suffix must equal the inverse of the consumed prefix.
The reducedness condition detects genuine termination. -/
structure Valid (s w : Tape X) : Prop where
  reduced : FreeGroup.IsReduced (letters u s)
  balance : eval u s = eval u w

omit [DecidableEq D] in
theorem Valid.start {w : Tape X} (h : eval u w = 1) : Valid u [] w :=
  ⟨FreeGroup.IsReduced.nil, h.symm⟩

omit [DecidableEq D] in
theorem Valid.finish {s : Tape X} (h : Valid u s []) : s = [] := by
  obtain ⟨v, hl, hr⟩ := FreeGroup.Red.exact.mp h.balance
  have h₁ := h.reduced.red_iff_eq.mp hl
  have h₂ := FreeGroup.IsReduced.nil.red_iff_eq.mp hr
  simpa [letters] using h₁.symm.trans h₂

theorem Valid.step {s w : Tape X} {x : Letter X} (h : Valid u s (x :: w)) :
    Valid u (advance u s x) w := by
  obtain ⟨hr, he⟩ := h
  rw [eval_cons] at he
  cases hb : bit u s x with
  | false =>
    obtain ⟨a, t, rfl, ha, hn, _⟩ := pop u s x hb
    rw [hn]
    rw [eval_cons, ha] at he
    refine ⟨?_, mul_left_cancel he⟩
    exact List.IsChain.tail hr
  | true =>
    rw [(push u s x hb).1]
    refine ⟨?_, by rw [eval_cons, eval_flip, he, inv_mul_cancel_left]⟩
    cases s with
    | nil => exact FreeGroup.IsReduced.singleton
    | cons a t =>
      change FreeGroup.IsReduced (label u (flip x) :: label u a :: letters u t)
      rw [FreeGroup.isReduced_cons_cons]
      refine ⟨?_, hr⟩
      have hd : label u a ≠ label u x := by simpa [bit] using hb
      change u x.1 = u a.1 → (!x.2) = a.2
      intro ha
      have hn : a.2 ≠ x.2 := fun eq => hd (Prod.ext ha.symm eq)
      generalize a.2 = b, x.2 = c at hn ⊢
      cases b <;> cases c <;> simp_all

/-- Every output alphabet sees a balanced copy of the second tape. -/
def shadow (s : Tape X) : Tape X → Tape X
  | [] => []
  | x :: w => echo u s x :: shadow (advance u s x) w

theorem shadow_length (s w : Tape X) : (shadow u s w).length = w.length := by
  induction w generalizing s <;> simp_all [shadow]

theorem eval_shadow {s w : Tape X} (v : X → E) (h : Valid u s w) :
    eval v (shadow u s w) = eval v s := by
  induction w generalizing s with
  | nil => rw [h.finish u]; rfl
  | cons x w ih =>
    rw [shadow, eval_cons, ih (h.step u)]
    cases hb : bit u s x with
    | false =>
      obtain ⟨a, t, rfl, _, hn, ha⟩ := pop u s x hb
      rw [ha, hn, eval_cons]
    | true =>
      obtain ⟨hn, ha⟩ := push u s x hb
      rw [ha, hn, eval_cons, eval_flip, mul_inv_cancel_left]

end OrderedPhases.Power.Stack
