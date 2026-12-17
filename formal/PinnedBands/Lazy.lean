import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hilbert-space estimates for a lazy rotation walk
Everything through the iteration estimate is in the Hilbert norm, with
no finite-dimensional hypothesis. The application takes functions on a
compact group and the isometries to be right translations.
-/

open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace PinnedBands

variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def mean (p : I → ℝ) (v : I → E) := ∑ i, p i • v i

theorem energy_drop (p : I → ℝ) (v : I → E) (x : E)
    (hs : ∑ i, p i = 1) (hn : ∀ i, ‖v i‖ = ‖x‖) :
    ∑ i, p i * ‖v i - mean p v‖ ^ 2 = ‖x‖ ^ 2 - ‖mean p v‖ ^ 2 := by
  let z := mean p v
  have hi : ∑ i, p i * ⟪v i,z⟫ = ‖z‖ ^ 2 := by
    simp_rw [← real_inner_smul_left]
    rw [← sum_inner]
    exact real_inner_self_eq_norm_sq z
  calc
    _ = ∑ i, (p i * ‖x‖ ^ 2 - 2 * (p i * ⟪v i,z⟫) + p i * ‖z‖ ^ 2) := by
      apply sum_congr rfl
      intro i _
      change p i * ‖v i - z‖ ^ 2 = _
      rw [norm_sub_sq_real, hn]
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hi, ← sum_mul, ← sum_mul, hs]
      dsimp [z]
      ring

theorem lazy_displacement (p : I → ℝ) (v : I → E) (x : E)
    (hs : ∑ i, p i = 1) (hn : ∀ i, ‖v i‖ = ‖x‖)
    (h : ∀ i, 0 ≤ p i) {a : ℝ} (ha : 0 ≤ a)
    (i j : I) (hj : v j = x) (hi : a ≤ p i) (hj' : a ≤ p j) :
    a * ‖v i - x‖ ^ 2 ≤ 4 * (‖x‖ ^ 2 - ‖mean p v‖ ^ 2) := by
  let z := mean p v
  have hu (l : I) (hl : a ≤ p l) :
      a * ‖v l - z‖ ^ 2 ≤ ‖x‖ ^ 2 - ‖z‖ ^ 2 := by
    apply (mul_le_mul_of_nonneg_right hl (sq_nonneg ‖v l - z‖)).trans
    rw [show ‖x‖ ^ 2 - ‖z‖ ^ 2 = _ from (energy_drop p v x hs hn).symm]
    exact single_le_sum (f := fun m => p m * ‖v m - z‖ ^ 2)
      (fun m _ => mul_nonneg (h m) (sq_nonneg _)) (mem_univ l)
  have hm : a * ‖v i - x‖ ^ 2 ≤
      a * (2 * ‖v i - z‖ ^ 2 + 2 * ‖x-z‖ ^ 2) := by
    apply mul_le_mul_of_nonneg_left _ ha
    have hb : ‖v i - x‖ ≤ ‖v i - z‖ + ‖x-z‖ := by
      simpa only [dist_eq_norm, norm_sub_rev z x] using dist_triangle (v i) z x
    nlinarith [sq_nonneg (‖v i - z‖ - ‖x-z‖), norm_nonneg (v i - x)]
  have h₂ := hu j hj'
  rw [hj] at h₂
  change a * ‖v i - x‖ ^ 2 ≤ 4 * (‖x‖ ^ 2 - ‖z‖ ^ 2)
  linarith [hu i hi]

omit [Fintype I] [InnerProductSpace ℝ E] in
/-- The cost of telescoping one word. -/
theorem word_cost (x : E) (w : List (E → E)) {b : ℝ}
    (h : ∀ f ∈ w, Isometry f ∧ dist (f x) x ≤ b) :
    dist (w.foldr (fun f y => f y) x) x ≤ w.length * b := by
  induction w with
  | nil => simp
  | cons f w ih =>
    obtain ⟨hf,hb⟩ := h f (List.mem_cons_self)
    have hw := ih (fun g hg => h g (List.mem_cons_of_mem f hg))
    rw [List.foldr_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact (dist_triangle _ (f x) x).trans (add_le_add (by rwa [hf.dist_eq]) hb)

/-- Iterate the loss estimate above its error floor. -/
theorem lazy_iteration (e : ℕ → ℝ) {q b : ℝ} (hq : 0 ≤ q)
    (hh : ∀ n, e (n+1) - b ≤ q * (e n - b)) (n : ℕ) :
    e n ≤ b + q ^ n * (e 0 - b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    linarith [hh n, mul_le_mul_of_nonneg_left ih hq]

end PinnedBands
