module

public import OrderedGluing.Stack

@[expose] public section

/-!
# Strict descent on the second copy

Binary encoding compares trajectories lexicographically. The maximal
players all have the same shadow. For a remaining player the shadow
has strictly smaller code than that maximum, even when the greedy
pairing of the second copy changes later.
-/

namespace OrderedPhases.Power.Stack

variable {X D E : Type*} [DecidableEq D] [DecidableEq E]
  (u : X → D) (v : X → E)

def code (s : Tape X) : Tape X → ℕ
  | [] => 0
  | x :: w => (if bit u s x then 2 ^ w.length else 0) + code (advance u s x) w

theorem code_lt (s w : Tape X) : code u s w < 2 ^ w.length := by
  induction w generalizing s with
  | nil => simp [code]
  | cons x w ih =>
    have h := ih (advance u s x)
    rw [code, List.length_cons, pow_succ]
    split <;> omega

theorem shadow_same {s w : Tape X} (h : code v s w = code u s w) :
    shadow v s w = shadow u s w := by
  induction w generalizing s with
  | nil => rfl
  | cons x w ih =>
    have hv := code_lt v (advance v s x) w
    have hu := code_lt u (advance u s x) w
    rw [code, code] at h
    have hb : bit v s x = bit u s x := by
      cases h₁ : bit v s x <;> cases h₂ : bit u s x <;> simp_all only [Bool.false_eq_true,
        Bool.true_eq_false, ite_true, ite_false] <;> omega
    have hn : advance v s x = advance u s x := by rw [advance, advance, hb]
    have he : echo v s x = echo u s x := by rw [echo, echo, hb]
    rw [hb, hn] at h
    rw [shadow, shadow, he, hn, ih (Nat.add_left_cancel h)]

theorem echo_pop {s : Tape X} {x : Letter X} (hu : bit u s x = false)
    (hv : bit v s x = false) :
    bit v s (echo u s x) = false ∧ advance v s (echo u s x) = advance u s x ∧
      advance v s x = advance u s x := by
  obtain ⟨a, t, rfl, _, hn, ha⟩ := pop u s x hu
  rw [ha, hn, advance, advance, hv]
  simp [bit]

theorem code_shadow_lt {s w : Tape X} (h : code v s w < code u s w) :
    code v s (shadow u s w) < code u s w := by
  induction w generalizing s with
  | nil => exact h
  | cons x w ih =>
    have hv := code_lt v (advance v s x) w
    have hu := code_lt u (advance u s x) w
    rw [code, code] at h
    rw [shadow, code, code, shadow_length]
    cases hb : bit u s x with
    | true =>
      obtain ⟨hn, he⟩ := push u s x hb
      rw [he, hn]
      rw [hb, hn] at h
      cases hc : bit v s x with
      | false =>
        have hl := code_lt v (advance v s x) (shadow u (flip x :: s) w)
        rw [shadow_length] at hl
        simp only [Bool.false_eq_true, ite_false, ite_true, zero_add]
        exact hl.trans_le (Nat.le_add_right _ _)
      | true =>
        have hn' := (push v s x hc).1
        rw [hn']
        rw [hc, hn'] at h
        exact Nat.add_lt_add_left (ih (Nat.lt_of_add_lt_add_left h)) _
    | false =>
      rw [hb] at h
      have hc : bit v s x = false := by
        cases he : bit v s x with
        | false => rfl
        | true =>
          simp only [he, ite_true, Bool.false_eq_true, ite_false] at h
          omega
      obtain ⟨ha, hn, ht⟩ := echo_pop u v hb hc
      rw [ha, hn]
      rw [hc, ht] at h
      exact Nat.add_lt_add_left (ih (Nat.lt_of_add_lt_add_left h)) _

end OrderedPhases.Power.Stack
