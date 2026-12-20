import DistinctPressure.RowTest

/-!
# From every finite guarded observation to the whole unresolved entropy

There is no uniform terminal precision, no assumption on the entropy of
refinements, and no lower bound on a nonzero source mass. The one-level
assumptions concern the entropy of the joint observation and the probability
of simultaneous activity in specified guards, as in Sections 2, 9 and 10.
-/

noncomputable section

namespace DistinctPressure.Scale

open Finset CollisionSum

variable {X : Type*} [MetricSpace X] [Fintype X] [Nonempty X]
  {p : X → ℝ} {A : ℝ → ℝ} {n s : ℕ} {ε ζ q b C I M : ℝ}

theorem guarded_tail (hn : 0 < n) (hM : 0 < M)
    (hp : ∀ x, 0 < p x) (hp' : ∑ x, p x = 1)
    (ha : Monotone A) (hI : ∀ x, A x ≤ I)
    (hε : 0 < ε) (hε' : ε < 1/2) (hm : Margins ε s q ζ) (hC : 0 ≤ C)
    (hb : 0 ≤ b) (hb' : b ≤ 1)
    (obs : ∀ x : ℝ, n ≤ x → Nonempty (RowTest p A (M ^ n) b ε ζ C x)) :
    ∀ h : ℝ, n ≤ h →
      entropy p id - score p (M ^ n) (2 * h) ≤
        (1 + 2 * ε) * (I - A (h / 2)) + 4 * (2 * C) / (3 * h ^ 2) +
          penalty X (2 * b) * ((Fintype.card X : ℝ) - 1) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hR := pow_pos hM n
  have hδ := penalty_nonneg (V := X) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hb)
  refine tail hn' hε hm (by positivity) hδ ha (score_mono hp hR) hI
    (count_lower (M ^ n)) (count_upper (M ^ n)) (score_exact p (M ^ n)) ?_
  intro x hx'
  obtain ⟨o⟩ := obs x hx'
  exact o.charge hp hp' ha hR hb hb' hε hε' hm.2.2.2.2.1 hC (hn'.trans_le hx')

theorem guarded_dyadic_tail (hn : 0 < n) (hM : 0 < M)
    (hp : ∀ x, 0 < p x) (hp' : ∑ x, p x = 1)
    (hx : (Fintype.card X : ℝ) ≤ M ^ n)
    (ha : Monotone A) (hI : ∀ x, A x ≤ I)
    (hε : 0 < ε) (hε' : ε < 1/2) (hm : Margins ε s q ζ) (hC : 0 ≤ C)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (hsmall : b ≤ ((M ^ 2 * 8) ^ n)⁻¹)
    (obs : ∀ x : ℝ, n ≤ x → Nonempty (RowTest p A (M ^ n) b ε ζ C x)) :
    ∀ h : ℝ, n ≤ h →
      entropy p id - score p (M ^ n) (2 * h) ≤
        (1 + 2 * ε) * (I - A (h / 2)) + 4 * (2 * C) / (3 * h ^ 2) +
          2 * ((8 : ℝ) ^ n)⁻¹ / Real.log 2 := by
  intro h hh
  have hmain := guarded_tail hn hM hp hp' ha hI hε hε' hm hC hb hb' obs h hh
  exact hmain.trans (add_le_add_right
    ((mul_comm _ _).le.trans (dyadic_budget (X := X) (V := X) hM n hb hsmall hx hx)) _)

end DistinctPressure.Scale
