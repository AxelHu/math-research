import DistinctPressure.CollisionSum.Neighbor
import DistinctPressure.CollisionSum.Budget

/-! From fixed-set probability bounds to the cumulative Shannon inequality.
The analytic input has exactly two parts: forcing an adjacent guard at a
mismatch, and an exponential estimate when specific guards are prescribed.
Guard 0 is the dummy left boundary. It may be declared never active. -/

noncomputable section
namespace DistinctPressure.CollisionSum

open Finset Real
open scoped Classical

variable {X G V Z : Type*} {k : ℕ}

def adjacent (i : Fin k) (s : Bool) : ℕ := if s then i.val + 1 else i.val

lemma adjacent_injective (s : Bool) :
    Function.Injective (fun i : Fin k => adjacent i s) := by
  intro i j h
  cases s <;> simp only [adjacent, Bool.false_eq_true, if_false, if_true,
    Nat.add_right_cancel_iff] at h <;> exact Fin.ext h

/-- All quantifiers in this predicate are for one prescribed pair of target rows.
In particular the witnesses may be different for every pair. -/
def guardWitness [Fintype G] (q : G → ℝ) (z : G → Row X k → Z)
    (v : X → V) (b : ℝ) (x y : Row X k) : Prop :=
  ∃ active : ℕ → G → Prop,
    (∀ g, z g y = z g x → ∀ i, v (x i) ≠ v (y i) → ∃ s, active (adjacent i s) g) ∧
    (∀ S : Finset ℕ, prob q (fun g => z g y = z g x ∧ ∀ j ∈ S, active j g)
      ≤ b ^ (2 * S.card))

theorem collision_of_guardWitness [Fintype G]
    {q : G → ℝ} (hq : ∀ g, 0 ≤ q g) {z : G → Row X k → Z}
    {v : X → V} {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    {x y : Row X k} (h : guardWitness q z v b x y) :
    collision q z x y ≤ (2 * b) ^ hamming (fun i => v (x i)) (fun i => v (y i)) := by
  obtain ⟨active, force, bound⟩ := h
  exact collision_of_neighbors hq z x y _ _ adjacent adjacent_injective
    active force hb hb1 bound

variable [Fintype X] [Nonempty X] [Fintype V] [Nonempty V]

/-- Resolution levels may have different numbers of targets, different
random data and different observation alphabets. Only the source stays fixed. -/
theorem cumulative_guard_budget {p : X → ℝ}
    (hp : ∀ x, 0 < p x) (hp1 : ∑ x, p x = 1)
    (v : ℕ → X → V) (parent : ℕ → V → V)
    (he : ∀ j x, v j x = parent j (v (j+1) x))
    (N : ℕ) (width : ℕ → ℕ) (hk : ∀ j < N, 0 < width j)
    {Guard Output : ℕ → Type*} [∀ j, Fintype (Guard j)]
    (q : ∀ j, Guard j → ℝ) (hq : ∀ j < N, ∀ g, 0 ≤ q j g)
    (hq1 : ∀ j < N, ∑ g, q j g = 1)
    (z : ∀ j, Guard j → Row X (width j) → Output j)
    {M b : ℝ} (hM : 0 < M) (n : ℕ)
    (hb : 0 ≤ b) (hb1 : b ≤ 1) (hsmall : b ≤ ((M ^ 2 * 8) ^ n)⁻¹)
    (hx : (Fintype.card X : ℝ) ≤ M ^ n) (hv : (Fintype.card V : ℝ) ≤ M ^ n)
    (hw : ∀ j < N, ∀ x y : Row X (width j), (∀ i, v j (y i) = v j (x i)) →
      guardWitness (q j) (z j) (v (j+1)) b x y) :
    entropy p (v N) - entropy p (v 0) ≤
      (∑ j ∈ range N, reported (wordLaw p (width j)) (q j)
        (fun r i => v j (r i)) (z j) / (width j : ℝ)) +
      2 * ((8 : ℝ) ^ n)⁻¹ / log 2 := by
  have h := cumulative_entropy hp hp1 v parent he N width hk q hq hq1 z
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hb)
    (fun j hj x y hxy =>
      collision_of_guardWitness (hq j hj) hb hb1 (hw j hj x y hxy))
  exact h.trans (add_le_add le_rfl (dyadic_budget hM n hb hsmall hx hv))

end DistinctPressure.CollisionSum
