import KleinCorrelations.Incidence
import KleinCorrelations.Game

/-!
# Exact equatorial correction on a primitive incidence line

The signed angle discrepancy is prescribed at each row. We first
remove an integer number of full turns to obtain a real compatibility
equation, and only then solve for the local angles.
-/

noncomputable section

open Real

namespace KleinCorrelations

variable {X J Q : Type*} [Fintype X] [Fintype J]

def phaseLoss (L : J → X → Q) (b : X → ℤ) (μ : X → ℝ) (θ : J → Q → ℝ) : ℝ :=
  ∑ x, μ x * ((1 - (-1 : ℝ) ^ b x * cos (∑ j, θ j (L j x))) / 2)

private def oriented (v : ℤ) (t : ℝ) : ℝ := if v < 0 then -t else t

private lemma oriented_mul (v : ℤ) (t : ℝ) :
    (v : ℝ) * oriented v t = (v.natAbs : ℝ) * t := by
  rw [Nat.cast_natAbs, Int.cast_abs]
  unfold oriented
  split
  next h =>
    have h' : (v : ℝ) < 0 := by exact_mod_cast h
    rw [abs_of_neg h']
    ring
  next h =>
    have h' : (0 : ℝ) ≤ v := by exact_mod_cast (not_lt.mp h)
    rw [abs_of_nonneg h']

private lemma correct_sign (b r k : ℤ) (d : ℝ) :
    (-1 : ℝ) ^ b * cos ((b : ℝ) * π + oriented r d - (k : ℝ) * (2 * π)) = cos d := by
  have he : cos (oriented r d) = cos d := by
    unfold oriented
    split <;> simp
  rw [cos_sub_int_mul_two_pi, cos_add, cos_int_mul_pi, sin_int_mul_pi, he,
    neg_one_zpow_eq_ite]
  split <;> ring

variable [DecidableEq J] [DecidableEq Q]

/-- Real local angles with the chosen signed cosine at every clause. -/
theorem realize_angles (L : J → X → Q) (b r : X → ℤ) (h : KernelLine L r)
    (hb : Odd (∑ x, r x * b x)) (d : X → ℝ)
    (hd : budget (fun x => (r x).natAbs) d = π) :
    ∃ θ : J → Q → ℝ, ∀ x, (-1 : ℝ) ^ b x * cos (∑ j, θ j (L j x)) = cos (d x) := by
  obtain ⟨n, hn⟩ := hb
  obtain ⟨u, hu⟩ := h.primitive
  have hn' : ∑ x, (r x : ℝ) * (b x : ℝ) = 2 * (n : ℝ) + 1 := by exact_mod_cast hn
  have hu' : ∑ x, (r x : ℝ) * (u x : ℝ) = 1 := by exact_mod_cast hu
  let a := fun x => (b x : ℝ) * π + oriented (r x) (d x) -
    ((u x * (n+1) : ℤ) : ℝ) * (2 * π)
  have ha : ∑ x, (r x : ℝ) * a x = 0 := by
    have hx (x : X) : (r x : ℝ) * a x =
        (r x : ℝ) * b x * π + ((r x).natAbs : ℝ) * d x -
          (r x : ℝ) * u x * (((n : ℝ) + 1) * (2 * π)) := by
      unfold a
      rw [mul_sub, mul_add, oriented_mul]
      push_cast
      ring
    unfold budget at hd
    simp_rw [hx]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hn', hd,
      ← Finset.sum_mul, hu']
    ring
  obtain ⟨θ, hθ⟩ := h.localize a ha
  refine ⟨θ, fun x => ?_⟩
  rw [hθ]
  exact correct_sign _ _ _ _

/-- The constrained minimum exists and is attained by a local angle array. -/
theorem phase_minimum (L : J → X → Q) (b r : X → ℤ) (μ : X → ℝ)
    (h : KernelLine L r) (hb : Odd (∑ x, r x * b x)) :
    ∃ d ∈ admissible (fun x => (r x).natAbs),
      IsMinOn (cost μ) (admissible (fun x => (r x).natAbs)) d ∧
      ∃ θ, phaseLoss L b μ θ = cost μ d := by
  obtain ⟨d, hd, hmin⟩ := exists_minimum μ h.nonzero
  obtain ⟨θ, hθ⟩ := realize_angles L b r h hb d hd.2
  refine ⟨d, hd, hmin, θ, Finset.sum_congr rfl fun x _ => ?_⟩
  rw [hθ, penalty_eq]

end KleinCorrelations
