import RealMultipliers.FourCorners

/-! Rectangular logarithm gains summed over all masks. -/

noncomputable section
namespace RealMultipliers.Masks
open Cube CrossRatio Finset
variable {τ : Type*} [Fintype τ] {b c r : ℝ} {X Y : τ → ℝ}

def mass (X : τ → ℝ) (t : τ → Bool) : ℝ :=
  ∑ i, if t i then X i else 0

theorem mass_nonneg (hx : ∀ i, 0 ≤ X i) (t : τ → Bool) : 0 ≤ mass X t := by
  apply sum_nonneg
  intro i _
  split
  · exact hx i
  · exact le_rfl

theorem mass_le (hx : ∀ i, 0 ≤ X i) (t : τ → Bool) : mass X t ≤ ∑ i, X i := by
  apply sum_le_sum
  intro i _
  split
  · exact le_rfl
  · exact hx i

theorem mass_flip [DecidableEq τ] (X : τ → ℝ) {t : τ → Bool} {i : τ}
    (h : t i = false) : mass X (invert i t) = mass X t + X i := by
  unfold mass
  have he : ∀ j : τ, (if invert i t j then X j else 0) =
      (if t j then X j else 0) + if j = i then X i else 0 := by
    intro j
    by_cases hj : j = i
    · subst j; simp [invert, h]
    · simp [invert, hj]
  simp_rw [he]
  rw [sum_add_distrib]
  simp

def observable (r b c : ℝ) (X Y : τ → ℝ) (t u : τ → Bool) : ℝ :=
  delta r c (b + mass X t) (mass Y u)

theorem joint_lower [DecidableEq τ] (hr : 0 < r) (hs : r < 1) (hb : 0 < b)
    (hc : 0 < c) (hc' : c ≤ 1-r) (hx : ∀ i, 0 ≤ X i) (hy : ∀ i, 0 ≤ Y i)
    (hp : b + ∑ i, X i ≤ 1) (hq : ∑ i, Y i ≤ 1) :
    let H := observable r b c X Y
    (2 : ℝ)^Fintype.card τ * (∑ i, (b*(1-r)*c/8) * (r^2*X i*Y i)) ≤
      2 * ((∑ t, H t (fun i => !(t i))) - ∑ t, H t t) := by
  classical
  intro H
  apply opposite
  intro i t u ht hu
  unfold H observable
  rw [mass_flip Y hu, mass_flip X ht, ← add_assoc b]
  apply lower hr hs hb hc hc' (le_add_of_nonneg_right (mass_nonneg hx t))
    (mass_nonneg hy u) (hx i) (hy i)
  · rw [add_assoc, ← mass_flip _ ht]
    exact (add_le_add le_rfl (mass_le hx _)).trans hp
  · rw [← mass_flip _ hu]
    exact (mass_le hy _).trans hq

end RealMultipliers.Masks
