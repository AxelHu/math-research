import RealMultipliers.KeyWindows

/-! Independent binary masks. Changing from equal to opposite masks
adds at least one half of the corresponding rectangle bounds in expectation.
The comparison is for an exact finite sum. -/

noncomputable section
namespace RealMultipliers.Cube
open Finset
variable {τ : Type*} [DecidableEq τ]

def invert (i : τ) (x : τ → Bool) (j : τ) : Bool :=
  if j = i then !(x j) else x j

def invertWithin (s : Finset τ) (x : τ → Bool) (j : τ) : Bool :=
  if j ∈ s then !(x j) else x j

theorem twice (i : τ) (x : τ → Bool) : invert i (invert i x) = x := by
  funext j
  unfold invert
  split <;> simp

def involution (i : τ) : (τ → Bool) ≃ (τ → Bool) :=
  ⟨invert i, invert i, twice i, twice i⟩

theorem insert_flip {s : Finset τ} {i : τ} (hi : i ∉ s) (x : τ → Bool) :
    invertWithin (insert i s) x = invert i (invertWithin s x) := by
  funext j
  by_cases hj : j = i
  · subst j; simp [invertWithin, invert, hi]
  · simp [invertWithin, invert, hj]

theorem commute (s : Finset τ) (i : τ) (x : τ → Bool) :
    invertWithin s (invert i x) = invert i (invertWithin s x) := by
  funext j
  by_cases hj : j = i
  · subst j; by_cases hs : i ∈ s <;> simp [invertWithin, invert, hs]
  · simp [invertWithin, invert, hj]

def total [Fintype τ] (H : (τ → Bool) → (τ → Bool) → ℝ) (s : Finset τ) : ℝ :=
  ∑ x, H x (invertWithin s x)

def RectangleBound (H : (τ → Bool) → (τ → Bool) → ℝ) (c : τ → ℝ) : Prop :=
  ∀ (i : τ) (x y : τ → Bool), x i = false → y i = false →
    c i ≤ H x (invert i y) + H (invert i x) y - H x y - H (invert i x) (invert i y)

variable {H : (τ → Bool) → (τ → Bool) → ℝ} {c : τ → ℝ}
    (R : RectangleBound H c)
include R

theorem paired (i : τ) (x y : τ → Bool) (h : y i = x i) :
    c i ≤ (H x (invert i y) - H x y) +
      (H (invert i x) y - H (invert i x) (invert i y)) := by
  cases hx : x i with
  | false =>
    linarith [R i x y hx (h.trans hx)]
  | true =>
    have he := R i (invert i x) (invert i y) (by simp [invert, hx]) (by simp [invert, h, hx])
    rw [twice, twice] at he
    linarith

variable [Fintype τ]

theorem next_mask {s : Finset τ} {i : τ} (hi : i ∉ s) :
    (Fintype.card (τ → Bool) : ℝ) * c i ≤
      2 * (total H (insert i s) - total H s) := by
  let f := fun x => H x (invertWithin (insert i s) x) - H x (invertWithin s x)
  have hp : ∀ x, c i ≤ f x + f (involution i x) := by
    intro x
    change _ ≤ f x + f (invert i x)
    unfold f
    rw [insert_flip hi, insert_flip hi, commute, twice]
    exact paired R i _ _ (by simp [invertWithin, hi])
  have hsum := sum_le_sum (s := univ) (fun x _ => hp x)
  rw [sum_add_distrib, (involution i).sum_comp, ← two_mul, sum_const, card_univ,
    nsmul_eq_mul] at hsum
  unfold total
  rwa [← sum_sub_distrib]

theorem aggregate (s : Finset τ) :
    (Fintype.card (τ → Bool) : ℝ) * (∑ i ∈ s, c i) ≤
      2 * (total H s - total H ∅) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, mul_add]
    linarith [next_mask R hi]

theorem opposite :
    (2 : ℝ)^Fintype.card τ * (∑ i, c i) ≤
      2 * ((∑ x, H x (fun i => !(x i))) - ∑ x, H x x) := by
  have h1 : ∀ x : τ → Bool, invertWithin univ x = fun i => !(x i) := by
    intro x; funext i; simp [invertWithin]
  have h0 : ∀ x : τ → Bool, invertWithin ∅ x = x := by
    intro x; funext i; simp [invertWithin]
  simpa [total, h1, h0] using aggregate R univ

end RealMultipliers.Cube
