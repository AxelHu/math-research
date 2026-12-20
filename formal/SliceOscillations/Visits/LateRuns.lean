import SliceOscillations.Visits.HighCounts

/-! Long low runs escape every linear range for every threshold
strictly below the essential maximum. The exclusion does not restrict the starting direction. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Visits.LateRuns

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Orbit Averages.Maximal Statistics HighCounts

variable {a : ℕ → ℝ} {v : Circle}

theorem outside (h : GrowingWindows.Law v a) (A : ℕ) {δ : ℝ} (p : δ < topLength) :
    ∀ᶠ n in atTop, ∀ s : ℕ, (∀ j < n, a (s+j) ≤ δ) → A*n < s := by
  obtain ⟨c,t,b⟩ := HighCounts.all p
  filter_upwards [b h A] with n f s low
  by_contra! u
  have eq : ∑ i ∈ Finset.range n, charge a δ (i+s) = 0 := by
    apply Finset.sum_eq_zero
    intro i r
    apply indicator_of_notMem
    change ¬ δ < a (i+s)
    rw [Nat.add_comm]
    exact (low _ (Finset.mem_range.mp r)).not_gt
  have g := f s u
  rw [frequency,avg,eq,mul_zero] at g
  exact t.not_ge g.le

theorem first (h : GrowingWindows.Law v a) {δ : ℝ} (p : 0 < δ) (q : δ < topLength)
    (u : Circle) {ε : ℝ} (t : 0 < ε) :
    ∃ r : ℕ → ℕ, (∀ n, dist (v * spin (r n)) u < ε ∧ ∀ j < n, |a (r n+j)| < δ) ∧
      (∀ n s, dist (v * spin s) u < ε → (∀ j < n, |a (s+j)| < δ) → r n ≤ s) ∧
      (∀ A : ℕ, ∀ᶠ n in atTop, A*n < r n) := by
  classical
  have exist (n : ℕ) : ∃ s, dist (v * spin s) u < ε ∧ ∀ j < n, |a (s+j)| < δ := by
    obtain ⟨s,_,m,r⟩ := FrequentRuns.long h n 0 u (lt_min t p)
    exact ⟨s,lt_of_lt_of_le m (min_le_left _ _),fun j b =>
      lt_of_lt_of_le (r j b) (min_le_right _ _)⟩
  refine ⟨fun n => Nat.find (exist n),fun n => Nat.find_spec (exist n),
    fun n _ b f => Nat.find_min' (exist n) ⟨b,f⟩,fun A => ?_⟩
  filter_upwards [outside h A q] with n b
  exact b _ fun j m => (le_abs_self _).trans ((Nat.find_spec (exist n)).2 j m).le

end SliceOscillations.Visits.LateRuns
