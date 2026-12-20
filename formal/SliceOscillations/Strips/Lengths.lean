import SliceOscillations.Strips.Records

/-! Integration across the entire projected line transfers the same constants to all angular records, with no assumption on the direction. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Strips.Lengths

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Samples Distribution.Angles Transfer.Graph Visits.LocalControl

theorem integral (v : Circle) {m n : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y, B v y m ≤ c * B v y n) : len (v * spin m) ≤ c * len (v * spin n) := by
  have u : tailLength v m ≤ ENNReal.ofReal c * tailLength v n := by
    rw [← first_moment,← first_moment,← lintegral_const_mul _ (GPCountBudget.measurable v n)]
    refine lintegral_mono fun y => ?_
    rw [← budget_real,← budget_real,← ENNReal.ofReal_mul hc]
    exact ENNReal.ofReal_le_ofReal (h y)
  have t : tailLength v n ≠ ∞ :=
    ne_top_of_le_ne_top (by norm_num : (25:ℝ≥0∞) ≠ ∞) (N_length _)
  have i := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top t) u
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc] at i
  exact i

theorem lower (v : Circle) (n k : ℕ) :
    q^k * len (v * spin n) ≤ len (v * spin (n+k)) := by
  have p : 0 < q^k := by unfold q; positivity
  rw [← le_inv_mul_iff₀ p]
  refine integral v (inv_nonneg.mpr p.le) fun y => ?_
  rw [le_inv_mul_iff₀ p,B,B,pow_add,q,← mul_assoc,mul_comm _ ((125/169:ℝ)^n)]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Growth.lower v y n k)) (by positivity)

theorem upper (v : Circle) (n k : ℕ) :
    len (v * spin (n+k)) ≤ factor k * len (v * spin n) := by
  have p := Rate.pos
  refine integral v (by unfold factor q; positivity) fun y => ?_
  rw [B,B,pow_add]
  refine (mul_le_mul_of_nonneg_left (Rate.all v y n k) (by positivity :
    (0:ℝ) ≤ (125/169)^n * (125/169)^k)).trans_eq ?_
  rw [factor,mul_pow,q]
  ring

theorem two (v : Circle) (n : ℕ) :
    len (v * spin (n+2)) ≤ (52 * q^2) * len (v * spin n) := by
  refine integral v (by unfold q; positivity) fun y => ?_
  have h : (count v y univ (n+2):ℝ) ≤ (count v y univ n:ℝ)*52 := by
    exact_mod_cast TwoSteps.count_two v y n
  rw [B,B,pow_add,q]
  refine (mul_le_mul_of_nonneg_left h (by positivity :
    (0:ℝ) ≤ (125/169)^n * (125/169)^2)).trans_eq ?_
  ring

theorem all (v : Circle) : Records.Controlled (fun i => len (v * spin i)) :=
  ⟨fun _ => (bound _).1,lower v,upper v,two v⟩

theorem graph (x : Torus) : Records.Controlled (Paths.Tracks.graph x).2 := by
  have h : (Paths.Tracks.graph x).2 = fun i => len (e x * spin i) := by
    funext i
    change len (e (x + i • Rotation.shift)) = _
    rw [Rotation.step]
  rw [h]
  exact all _

end SliceOscillations.Strips.Lengths
