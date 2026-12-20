import AnalyticOverlaps.FieldGuard

/-!
# Common lengths and nested domains for flow tracking

A single list and mesh work for every sufficiently large common
length. The compact guard L may contain the closure of the invariant
inner domain D. The original alphabet is read on D itself.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology

variable {ι : Type*}

def Tracking (D J : Set ℂ) (T : ℝ) (X : ℝ → ℂ → ℂ) (ε : ℝ)
    (N : ℕ) (t : ℝ) (w : List (ℂ → ℂ)) : Prop :=
  0 < N ∧ 0 < t ∧ t ≤ ε ∧ N * t = T ∧
  AnalyticOnNhd ℂ ((run w)^[N]) J ∧
  (∀ x ∈ J, ‖(run w)^[N] x - X T x‖ ≤ ε) ∧
  (∀ n : ℕ, n ≤ N → ∀ x ∈ J,
    (run w)^[n] x ∈ D ∧ ‖(run w)^[n] x - X (n * t) x‖ ≤ ε) ∧
  (∀ n : ℕ, n < N → ∀ u v, w = u ++ v → ∀ x ∈ J,
    run u ((run w)^[n] x) ∈ D ∧ ‖run u ((run w)^[n] x) - X (n * t) x‖ ≤ ε)

def Executable (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (D L J : Set ℂ)
    (T : ℝ) (X : ℝ → ℂ → ℂ) (ε : ℝ) : Prop :=
  ∃ (N : ℕ) (t : ℝ) (w : List (ℂ → ℂ)), Tracking D J T X ε N t w ∧
    ∀ᶠ m : ℕ in atTop, ∃ c : Encoding ι, c.Valid Ω φ L ε m w ∧ Executed D φ J c w N

end AnalyticOverlaps.Field
