import NoSingleWindow.State
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
Exact weighted release. x is the weight of one whole row. The
compensating sums have weight λ, the earlier product.
-/
namespace NoSingleWindow
open Finset

def energy (z e : ℕ → ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, ((1+x) * z (i+1) + e (i+1)) * x^i

def centre (d : ℕ) (x : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ range n, (min (i+1) d : ℕ) * x^i

theorem telescoping {d t : ℕ} {z e : ℕ → ℕ} (h : Injection d z e)
    (held : ∀ i, d < i → i ≤ d+t → e i = 0 ∧ z i + z (i-1) = d)
    (x : ℝ) (n : ℕ) (hn : n ≤ d+t) :
    energy z e x n = centre d x n + z n * x^n := by
  induction n with
  | zero => simp [energy, centre, h.1]
  | succ n ih =>
    have step : z (n+1) + e (n+1) + z n = min (n+1) d := by
      by_cases hi : n+1 ≤ d
      · exact (h.2.2 (n+1) (by omega) hi).2.trans (min_eq_left hi).symm
      · obtain ⟨he, hz⟩ := held (n+1) (by omega) hn
        rw [he, add_zero, min_eq_right (by omega : d ≤ n+1)]
        exact hz
    have stepR : ((z (n+1)) : ℝ) + e (n+1) + z n = (min (n+1) d : ℕ) := by
      simpa only [Nat.cast_add] using congrArg (fun k : ℕ => (k : ℝ)) step
    have prior := ih (by omega)
    unfold energy centre at prior ⊢
    rw [sum_range_succ, sum_range_succ, prior, pow_succ, ← stepR]
    ring

/-- One legal address with an arbitrary prescribed visible letter. -/
theorem weighted_release (d t a s : ℕ) (ha : a ≤ 1) (hs : a+s ≤ 2*d) :
    ∃ (c : ℕ) (z e : ℕ → ℕ), a+c ≤ d ∧ c + z (d+t) = s ∧
      (∀ i, i ≤ d+t → e i ≤ 1 ∧ z i + e i ≤ d) ∧
      (∀ i, d < i → i ≤ d+t → e i = 0) ∧
      ∀ x lam : ℝ,
        lam * energy z e x (d+t) + (a + lam * (1+x) * c) * x^(d+t) =
        lam * centre d x (d+t) + (a + lam * s + lam * x * c) * x^(d+t) := by
  obtain ⟨c, z, e, hc, hz, hi, held, legal⟩ := release d t a s ha hs
  refine ⟨c, z, e, hc, hz, legal, fun i l u => (held i l u).1, ?_⟩
  intro x lam
  have he : (c : ℝ) + z (d+t) = s := by
    simpa only [Nat.cast_add] using congrArg (fun k : ℕ => (k : ℝ)) hz
  rw [telescoping hi held x _ le_rfl, ← he]
  ring

end NoSingleWindow
