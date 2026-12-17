import MultiplicativeConvolutions.Exchange

/-!
One exchange for a whole family of separated tests. A successful move
preserves every earlier test and its own eligibility, but it is allowed
to change every later test. There is no independence assumption.
-/

namespace ResonantClocks
open scoped Classical

variable {A I : Type*} [LinearOrder I]

def Wins (test : I → A → Prop) (i : I) (x : A) : Prop :=
  test i x ∧ ∀ j < i, ¬ test j x

theorem unique_win {test : I → A → Prop} {i j : I} {x : A}
    (hi : Wins test i x) (hj : Wins test j x) : i = j := by
  rcases lt_trichotomy i j with h|h|h
  · exact (hj.2 i h hi.1).elim
  · exact h
  · exact (hi.2 j h hj.1).elim

noncomputable def firstMove (test : I → A → Prop) (swap : I → A → A) (x : A) : A :=
  if h : ∃ i, Wins test i x then swap h.choose x else x

theorem firstMove_at {test : I → A → Prop} {i : I} {x : A}
    (h : Wins test i x) (swap : I → A → A) : firstMove test swap x = swap i x := by
  have he : ∃ i, Wins test i x := ⟨i,h⟩
  rw [firstMove, dif_pos he, unique_win he.choose_spec h]

theorem first_involution (test : I → A → Prop) (swap : I → A → A)
    (hinv : ∀ i, Function.Involutive (swap i))
    (hs : ∀ i x, test i x → ∀ j ≤ i, test j (swap i x) ↔ test j x) :
    Function.Involutive (firstMove test swap) := by
  intro x
  by_cases hw : ∃ i, Wins test i x
  · obtain ⟨i,hi⟩ := hw
    have hw' : Wins test i (swap i x) :=
      ⟨(hs i x hi.1 i le_rfl).mpr hi.1, fun j hj h =>
        hi.2 j hj ((hs i x hi.1 j hj.le).mp h)⟩
    rw [firstMove_at hi, firstMove_at hw']
    exact hinv i x
  · have hf : firstMove test swap x = x := by rw [firstMove, dif_neg hw]
    rw [hf,hf]

theorem first_weight (test : I → A → Prop) (swap : I → A → A) (p : A → ℝ)
    (hp : ∀ i x, p (swap i x) = p x) (x : A) :
    p (firstMove test swap x) = p x := by
  rw [firstMove]
  split
  · exact hp _ _
  · rfl

theorem first_preserves [Fintype A] (test : I → A → Prop)
    (swap : I → A → A) (p : A → ℝ)
    (hinv : ∀ i, Function.Involutive (swap i))
    (hs : ∀ i x, test i x → ∀ j ≤ i, test j (swap i x) ↔ test j x)
    (hp : ∀ i x, p (swap i x) = p x) (f : A → ℝ) :
    ∑ x, p x * f (firstMove test swap x) = ∑ x, p x * f x :=
  MultiplicativeConvolutions.swap_preserves _ _ (first_involution _ _ hinv hs)
    (first_weight _ _ _ hp) _

/-- A single upper bound on the mass of jumps for a stationary
involutive coupling bounds the total over the separated scales. -/
theorem all_trials [Fintype A] [Fintype I] (test : I → A → Prop)
    (swap : I → A → A) (p : A → ℝ) (jump : A → A → Prop)
    (hinv : ∀ i, Function.Involutive (swap i))
    (hs : ∀ i x, test i x → ∀ j ≤ i, test j (swap i x) ↔ test j x)
    (hp : ∀ i x, p (swap i x) = p x) (hn : ∀ x, 0 ≤ p x)
    (hj : ∀ i x, test i x → jump x (swap i x))
    (v : I → ℝ) (c η : ℝ)
    (htrial : ∀ i, c * v i ≤ ∑ x, if Wins test i x then p x else 0)
    (hu : ∀ T : A → A, Function.Involutive T → (∀ x, p (T x) = p x) →
        (∑ x, if jump x (T x) then p x else 0) ≤ η) :
    c * ∑ i, v i ≤ η := by
  rw [Finset.mul_sum]
  apply (Finset.sum_le_sum (fun i _ => htrial i)).trans
  rw [Finset.sum_comm]
  apply le_trans _ (hu _ (first_involution _ _ hinv hs) (first_weight _ _ _ hp))
  apply Finset.sum_le_sum
  intro x _
  by_cases hw : ∃ i, Wins test i x
  · obtain ⟨i,hi⟩ := hw
    rw [Finset.sum_eq_single i]
    · rw [firstMove_at hi, if_pos hi, if_pos (hj i x hi.1)]
    · intro j _ hji
      exact if_neg fun hh => hji (unique_win hh hi)
    · simp
  · have he : ∀ i, ¬ Wins test i x := not_exists.mp hw
    simp only [he, ite_false, Finset.sum_const_zero]
    split
    · exact hn _
    · exact le_rfl

end ResonantClocks
