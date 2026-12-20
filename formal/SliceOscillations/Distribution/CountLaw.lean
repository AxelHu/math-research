import SliceOscillations.Distribution.Angles

/-! Normalized exact counts track the length observable in absolute
Cesàro mean. The offset law gives a common bound on the entire sample
sequence at a fixed positive-density observation. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Distribution.CountLaw

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Averages.Offsets Averages.Maximal Transfer.Graph Angles

def sample (v : Circle) (y : ℝ) (n : ℕ) := B v y n / density v y

def law (v : Circle) (y : ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, Continuous φ →
    Tendsto (avg (fun n => φ (sample v y n))) atTop (𝓝 (value φ))

theorem inverse_inside {v : Circle} {y : ℝ} {n : ℕ} {w : Word n}
    (h : w ∈ hit v y univ n) :
    Averages.OffsetCount.address v y w ∈ Icc (-(25/2)) (25/2) := by
  have a := hit_iff.mp h
  rw [Y_eq] at a
  obtain ⟨_,⟨_,⟨x,rfl⟩,rfl⟩,rfl⟩ := a
  rw [← Transfer.Tests.inverse,Branches.left]
  exact abs_le.mp (((projection_le _ _).trans (tiny.code_bound x)).trans
    (by norm_num [tiny]))

theorem bounded {v : Circle} {y : ℝ} (p : 0 < density v y)
    (h : Averages.Intervals.Law v y) :
    ∃ M : ℝ, (∀ n, sample v y n ∈ Icc 0 M) ∧ (∀ n, len (v * spin n) ∈ Icc 0 M) := by
  obtain ⟨C,u⟩ := (h (-(25/2)) (25/2) (by norm_num)).bddAbove_range
  refine ⟨max (C / density v y) 25,fun n => ⟨?_,?_⟩,?_⟩
  · unfold sample B
    positivity
  · refine (div_le_div_of_nonneg_right (show B v y n ≤ C from ?_) p.le).trans
      (le_max_left _ _)
    refine le_trans ?_ (u (mem_range_self n))
    unfold B interval Averages.OffsetCount.mass GPBranchCount.count
    refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Finset.card_le_card ?_)) (by positivity)
    exact fun _ hw => selected_iff.mpr (inverse_inside hw)
  exact fun n => ⟨(Angles.bound _).1,(Angles.bound _).2.trans (le_max_right _ _)⟩

theorem distance {v : Circle} {y : ℝ} (p : 0 < density v y)
    (h : Tendsto (avg (Transfer.Graph.error v y)) atTop (𝓝 0)) :
    Tendsto (avg (fun n => |sample v y n - len (v * spin n)|)) atTop (𝓝 0) := by
  have e (n : ℕ) : |sample v y n - len (v * spin n)| =
      Transfer.Graph.error v y n / density v y := by
    rw [sample,div_sub' p.ne',abs_div,abs_of_pos p,Transfer.Graph.error,len]
  have t := h.div_const (density v y)
  rw [zero_div] at t
  refine t.congr' (Eventually.of_forall fun n => ?_)
  simp only [avg,e,← Finset.sum_div,mul_div_assoc]

theorem read {v : Circle} {y : ℝ} (p : 0 < density v y)
    (h : Averages.Intervals.Law v y)
    (a : Tendsto (avg (Transfer.Graph.error v y)) atTop (𝓝 0))
    (t : Angles.Typical v) : law v y := by
  obtain ⟨M,u,b⟩ := bounded p h
  intro φ c
  exact AverageBound.pass (AverageBound.continuous u b (distance p a) c) (t φ c)

theorem all : ∀ᵐ θ : ℝ, ∀ᵐ y ∂volume.restrict (N (Circle.exp θ)),
    0 < density (Circle.exp θ) y ∧ law (Circle.exp θ) y := by
  filter_upwards [GPLocalSlices.almost_everywhere,Transfer.Hits.scalar,
    Transfer.Period.all,Angles.typical] with θ s a h t
  let v := Circle.exp θ
  have ac : sigma v ≪ volume := s.1.trans Measure.absolutelyContinuous_restrict
  have p := (Measure.rnDeriv_pos ac).filter_mono s.2.1.ae_le
  filter_upwards [p,ae_restrict_of_ae (Measure.rnDeriv_lt_top (sigma v) volume),
    ae_restrict_of_ae a,ae_restrict_of_ae h] with y pos fin d i
  have u : 0 < density v y := ENNReal.toReal_pos pos.ne' fin.ne
  exact ⟨u,read u i d t⟩

end SliceOscillations.Distribution.CountLaw
