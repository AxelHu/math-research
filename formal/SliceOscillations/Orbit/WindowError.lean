import SliceOscillations.Orbit.Ranges
import SliceOscillations.Orbit.ContinuousWindows

/-! On blocks contained in a fixed multiple of the prefix, one
continuous angular approximation controls every tuple of lags. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Orbit.WindowError

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Averages.Maximal Approximation ContinuousWindows

variable {d : ℕ}

theorem threshold (B : ℝ) (d A : ℕ) {ε : ℝ} (p : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧
    ε/3 + |B| * ((d:ℝ)*(((A:ℝ)+1)*δ)) < ε/2 := by
  let f := fun t : ℝ => ε/3 + |B| * ((d:ℝ)*(((A:ℝ)+1)*t))
  have c : Continuous f := by unfold f; fun_prop
  have b : f 0 < ε/2 := by simp only [f,mul_zero,add_zero]; linarith
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), f t < ε/2 :=
    (c.continuousWithinAt).eventually (gt_mem_nhds b)
  have u : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  exact (u.and h).exists

theorem approximation {a : ℕ → ℝ} {x : Torus} {M : ℝ} (h : ∀ n, a n ∈ Icc 0 M)
    (law : WindowLaw.Law (e x) a) {φ : Test d} (c : Continuous φ)
    (A : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∃ g : Torus → ℝ, ∀ᶠ n in atTop, ∀ (l : Fin d → ℕ) (s : ℕ),
      (∀ j, s+l j ≤ A*n) → |sample (e x) a φ l s n - expected g φ l| < ε := by
  let K := (univ : Set Circle) ×ˢ (univ : Set (Fin d)).pi (fun _ => Icc 0 M)
  have compact : IsCompact K := isCompact_univ.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  obtain ⟨B,u⟩ := CompactTests.estimate compact c (by positivity : 0 < ε/3)
  obtain ⟨δ,r,b⟩ := threshold B d A p
  obtain ⟨g,q,v,t⟩ := Approximation.estimate h law r
  refine ⟨g,?_⟩
  filter_upwards [(Ranges.large A).eventually t,ContinuousWindows.uniform x q c (half_pos p),
    eventually_gt_atTop 0] with n small ang hn l s limits
  have z (i : ℕ) :
      |φ (Windows.read l (WindowLaw.directions (e x)) a (i+s)) -
        φ (Windows.read l (WindowLaw.directions (e x)) (observed x g) (i+s))| ≤
        ε/3 + |B| * Ranges.span l s (error a x g) i := by
    apply le_trans (u _ ⟨mem_univ _,fun _ _ => h _⟩ _ ⟨mem_univ _,fun _ _ => v _⟩ _
      (Windows.distance _ _ _ _ _))
    exact add_le_add_right (mul_le_mul_of_nonneg_right (le_abs_self B)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)) _
  have y : avg (Ranges.span l s (error a x g)) n ≤ (d:ℝ) * (((A:ℝ)+1)*δ) :=
    (Ranges.bound (fun _ => abs_nonneg _) limits hn).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left small.le (by positivity)) (by positivity))
  have e' : |sample (e x) a φ l s n - sample (e x) (observed x g) φ l s n| < ε/2 :=
    lt_of_le_of_lt ((AverageBound.absolute _ _ _).trans (AverageBound.affine z hn))
      (lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left y (abs_nonneg B)) _) b)
  exact lt_of_le_of_lt (abs_sub_le _ _ _) ((add_lt_add e' (ang l s)).trans_eq (add_halves ε))

end SliceOscillations.Orbit.WindowError
