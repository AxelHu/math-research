import SliceOscillations.Extrema.TestBounds
import SliceOscillations.Extrema.Excess

/-! A single continuous strict upper approximation works simultaneously
for the predicted means of every lag tuple. Only fixed-lag empirical
limits are used in identifying these targets. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Extrema.CompareTarget

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Orbit Averages.Maximal Approximation ContinuousWindows TestBounds

variable {d : ℕ} {a : ℕ → ℝ} {x : Torus} {φ : Test d} {M : ℝ}

theorem all (h : ∀ i, a i ∈ Icc 0 M) (law : WindowLaw.Law (e x) a)
    (c : Continuous φ) {ε : ℝ} (p : 0 < ε) :
    ∃ g : Torus → ℝ, Continuous g ∧ (∀ z, Angles.phase z < g z) ∧
      ∀ l : Fin d → ℕ, |WindowLaw.joint l φ - expected g φ l| ≤ ε := by
  let C := max M 26
  have u (i : ℕ) : a i ∈ Icc 0 C := ⟨(h i).1,(h i).2.trans (le_max_left _ _)⟩
  obtain ⟨B,w⟩ := CompactTests.estimate (compact d C) c (by positivity : 0 < ε/3)
  obtain ⟨δ,r,b⟩ := WindowError.threshold B d 1 p
  obtain ⟨g,q,m,v,t⟩ := Excess.small law r
  have hg (i : ℕ) : observed x g i ∈ Icc 0 C :=
    ⟨(v _).1,(v _).2.trans (le_max_right _ _)⟩
  refine ⟨g,q,m,fun l => ?_⟩
  have err : ∀ᶠ n in atTop, |sample (e x) a φ l 0 n - expected g φ l| ≤ ε := by
    filter_upwards [(Ranges.large 1).eventually t,ContinuousWindows.uniform x q c (half_pos p),
      eventually_gt_atTop 0,eventually_ge_atTop (Finset.univ.sup l)] with n small ang hn later
    have limits (j : Fin d) : 0+l j ≤ 1*n := by
      rw [zero_add,one_mul]
      exact (Finset.le_sup (f := l) (Finset.mem_univ j)).trans later
    have z (i : ℕ) :
        |φ (Windows.read l (WindowLaw.directions (e x)) a (i+0)) -
          φ (Windows.read l (WindowLaw.directions (e x)) (observed x g) (i+0))| ≤
          ε/3 + |B| * Ranges.span l 0 (error a x g) i := by
      apply le_trans (w _ ⟨mem_univ _,fun _ _ => u _⟩ _ ⟨mem_univ _,fun _ _ => hg _⟩ _
        (Windows.distance _ _ _ _ _))
      exact add_le_add_right (mul_le_mul_of_nonneg_right (le_abs_self B)
        (Finset.sum_nonneg fun _ _ => abs_nonneg _)) _
    have y : avg (Ranges.span l 0 (error a x g)) n ≤ (d:ℝ) * ((((1:ℕ):ℝ)+1)*δ) := by
      exact (Ranges.bound (fun _ => abs_nonneg _) limits hn).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left small.le (by positivity)) (by positivity))
    have e' : |sample (e x) a φ l 0 n - sample (e x) (observed x g) φ l 0 n| < ε/2 := by
      exact lt_of_le_of_lt ((AverageBound.absolute _ _ _).trans (AverageBound.affine z hn))
        (lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left y (abs_nonneg B)) _) b)
    exact (lt_of_le_of_lt (abs_sub_le _ _ _) ((add_lt_add e' (ang l 0)).trans_eq
      (add_halves ε))).le
  exact le_of_tendsto (((origin law c l).sub_const (expected g φ l)).abs) err

end SliceOscillations.Extrema.CompareTarget
