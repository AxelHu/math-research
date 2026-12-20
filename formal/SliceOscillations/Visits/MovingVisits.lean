import SliceOscillations.Visits.PositiveFloor

/-! The positive frequency of near-zero patterns is uniform over
admissible moving lags, prescribed directions and all typical observations.
The length thresholds may depend on the individual observation. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Visits.MovingVisits

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution WindowLaw Orbit Orbit.VanishingWindows Averages.Maximal

variable {d : ℕ} {v : Circle} {a : ℕ → ℝ}

def frequency (v : Circle) (a : ℕ → ℝ) (l : Fin d → ℕ) (u : Circle) (ε : ℝ)
    (s : ℕ) := avg (fun i => FrequentRuns.indicator l v a u ε (i+s))

theorem fixed (d : ℕ) (u : Circle) {ε : ℝ} (p : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ {v : Circle} {a : ℕ → ℝ}, GrowingWindows.Law v a →
      ∀ A : ℕ, ∀ᶠ n in atTop, ∀ (l : Fin d → ℕ) (s : ℕ), (∀ j, s+l j ≤ A*n) →
        c < frequency v a l u ε s n := by
  obtain ⟨b,q,g⟩ := PositiveFloor.all d u p
  refine ⟨b/2,half_pos q,fun {v a} h A => ?_⟩
  filter_upwards [h d (bump u ε) (VanishingWindows.continuous _ _) A _ (half_pos q)]
    with n t l s valid
  have e := (abs_lt.mp (t l s valid)).1
  have z : b/2 < ContinuousWindows.sample v a (bump u ε) l s n := by
    linarith [g l]
  apply lt_of_lt_of_le z
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun i _ => FrequentRuns.lower l u p (i+s))) (by positivity)

theorem move (l : Fin d → ℕ) {u w : Circle} {ε : ℝ} (h : dist w u < ε/2) (s n : ℕ) :
    frequency v a l u (ε/2) s n ≤ frequency v a l w ε s n := by
  have sub : FrequentRuns.near l v a u (ε/2) ⊆ FrequentRuns.near l v a w ε := by
    intro k b
    have g := dist_triangle (v * spin k) u w
    rw [dist_comm u w] at g
    exact ⟨by linarith [b.1],fun j => by linarith [b.2 j,dist_nonneg (x := w) (y := u)]⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (n:ℝ)⁻¹)
  apply Finset.sum_le_sum
  intro i _
  unfold FrequentRuns.indicator
  by_cases t : i+s ∈ FrequentRuns.near l v a u (ε/2)
  · rw [indicator_of_mem t,indicator_of_mem (sub t)]
  rw [indicator_of_notMem t]
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

def works (d : ℕ) (ε : ℝ) (S : Set Circle) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ {v : Circle} {a : ℕ → ℝ}, GrowingWindows.Law v a →
    ∀ A : ℕ, ∀ᶠ n in atTop, ∀ (l : Fin d → ℕ) (s : ℕ), (∀ j, s+l j ≤ A*n) →
      ∀ u ∈ S, c < frequency v a l u ε s n

theorem everywhere (d : ℕ) {ε : ℝ} (p : 0 < ε) : works d ε univ := by
  refine (isCompact_univ : IsCompact (univ : Set Circle)).induction_on
    (p := works d ε) ?_ ?_ ?_ ?_
  · exact ⟨1,one_pos,fun {_ _} _ _ => Eventually.of_forall fun _ _ _ _ _ h => False.elim h⟩
  · rintro _ _ a ⟨c,q,h⟩
    refine ⟨c,q,fun {_ _} b A => ?_⟩
    filter_upwards [h b A] with n m l s t u g
    exact m l s t u (a g)
  · rintro _ _ ⟨c,q,h⟩ ⟨b,v,t⟩
    refine ⟨min c b,lt_min q v,fun {_ _} k A => ?_⟩
    filter_upwards [h k A,t k A] with n f g l s j u r
    exact r.elim (fun m => lt_of_le_of_lt (min_le_left _ _) (f l s j u m))
      (fun m => lt_of_le_of_lt (min_le_right _ _) (g l s j u m))
  · intro u _
    obtain ⟨c,q,h⟩ := fixed d u (half_pos p)
    refine ⟨ball u (ε/2),mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ (half_pos p)),
      c,q,fun {_ _} k A => ?_⟩
    filter_upwards [h k A] with n b l s j w g
    exact lt_of_lt_of_le (b l s j) (move l g s n)

theorem all (d : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ {v : Circle} {a : ℕ → ℝ}, GrowingWindows.Law v a →
      ∀ A : ℕ, ∀ᶠ n in atTop, ∀ (l : Fin d → ℕ) (s : ℕ), (∀ j, s+l j ≤ A*n) →
        ∀ u : Circle, c < frequency v a l u ε s n := by
  obtain ⟨c,q,h⟩ := everywhere d p
  refine ⟨c,q,fun {v a} k A => ?_⟩
  filter_upwards [h k A] with n b l s j u
  exact b l s j u (mem_univ _)

end SliceOscillations.Visits.MovingVisits
