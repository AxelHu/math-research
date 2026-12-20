import SliceOscillations.Strips.Separated
import SliceOscillations.Strips.Heavy

/-! Six hits force the folded slope into one of three short windows. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Strips.Medium

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Pigeon

def zone (t : ℝ) : Prop :=
  t ≤ 1/25 ∨ t ∈ Icc (12/25) (13/25) ∨ 24/25 ≤ t

variable {S : Finset ℕ} {t w : ℝ}

theorem corner (s : Pigeon.Rows S) (m : 5 < S.card) (a : Rows.Allowed S t w)
    (q : w ≤ 39/200) (b : t ≤ 39/200) : t ≤ 1/25 := by
  have h : 2*t ≤ w := by
    rcases Six.near s m with g|g|g
    · have z := Rows.small (a 2 g) (by norm_num;linarith)
      norm_num at z
      linarith
    · have z := Rows.small (a 3 g) (by norm_num;linarith)
      have p : 0 ≤ w := le_trans (abs_nonneg _) (a 3 g).choose_spec
      norm_num at z
      linarith
    have z := Rows.small (a 4 g) (by norm_num;linarith)
    have p : 0 ≤ w := le_trans (abs_nonneg _) (a 4 g).choose_spec
    norm_num at z
    linarith
  by_contra! u
  rcases Six.far s m with g|g|g|g
  · exact Thin.reject a 5 0 (by norm_num;linarith) (by norm_num;linarith) g
  · exact Thin.reject a 6 0 (by norm_num;linarith) (by norm_num;linarith) g
  · exact Thin.reject a 7 0 (by norm_num;linarith) (by norm_num;linarith) g
  exact Thin.reject a 8 0 (by norm_num;linarith) (by norm_num;linarith) g

theorem middle (s : Pigeon.Rows S) (m : 5 < S.card) (a : Rows.Allowed S t w)
    (q : w ≤ 39/200) (b : 39/200 < t) (c : t < 161/200) :
    t ∈ Icc (12/25) (13/25) := by
  have n₁ := Thin.reject a 1 0 (by norm_num;linarith) (by norm_num;linarith)
  have g := Separated.two s m n₁
  have h : 1-w ≤ 2*t := by
    by_contra! z
    exact Thin.reject a 2 0 (by norm_num;linarith) (by norm_num;linarith) g
  have h' : 2*t ≤ 1+w := by
    by_contra! z
    exact Thin.reject a 2 1 (by norm_num;linarith) (by norm_num;linarith) g
  have n₃ := Thin.reject a 3 1 (by norm_num;linarith) (by norm_num;linarith)
  obtain ⟨i,j⟩ := Separated.larger s m n₁ n₃
  have r : 2-w ≤ 4*t := by
    by_contra! z
    exact Thin.reject a 4 1 (by norm_num;linarith) (by norm_num;linarith) i
  have r' : 4*t ≤ 2+w := by
    by_contra! z
    exact Thin.reject a 4 2 (by norm_num;linarith) (by norm_num;linarith) i
  constructor
  · by_contra! z
    exact Thin.reject a 10 4 (by norm_num;linarith) (by norm_num;linarith) j
  by_contra! z
  exact Thin.reject a 10 5 (by norm_num;linarith) (by norm_num;linarith) j

theorem force (s : Pigeon.Rows S) (m : 5 < S.card) (a : Rows.Allowed S t w)
    (q : w ≤ 39/200) : zone t := by
  by_cases b : t ≤ 39/200
  · exact Or.inl (corner s m a q b)
  by_cases c : 161/200 ≤ t
  · have h := corner s m (Heavy.mirror a) q (by linarith)
    exact Or.inr (Or.inr (by linarith))
  exact Or.inr (Or.inl (middle s m a q (by linarith) (by linarith)))

theorem five {v : Circle} (h : ¬zone (Scale.slope v)) : Children.Cap v 5 := by
  intro y
  rw [← Rows.card]
  exact le_of_not_gt fun m => h (force (Rows.rows v y) m (Rows.allowed v y) (Scale.whole v))

theorem edge (h : Heavy.edge t) : zone t := by
  rcases h with b|b
  · exact Or.inl (by linarith)
  exact Or.inr (Or.inr (by linarith))

end SliceOscillations.Strips.Medium
