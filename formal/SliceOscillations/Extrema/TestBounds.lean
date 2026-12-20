import SliceOscillations.Extrema.BlockMath

/-! The ambient direction is unconstrained in the order hypotheses.
Bounds are uniform over the entire tuple of time lags. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Extrema.TestBounds

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Orbit.ContinuousWindows Averages.Maximal

variable {d : ℕ} {a b : ℕ → ℝ} {v : Circle} {φ : Test d} {M : ℝ}

def trace (v : Circle) (a : ℕ → ℝ) (φ : Test d) (l : Fin d → ℕ) (i : ℕ) :=
  φ (Windows.read l (WindowLaw.directions v) a i)

def Increasing (φ : Test d) : Prop :=
  ∀ u : Circle, ∀ x y : Fin d → ℝ, (∀ j, 0 ≤ x j) → (∀ j, x j ≤ y j) → φ (u,x) ≤ φ (u,y)

def box (d : ℕ) (M : ℝ) :=
  (univ : Set Circle) ×ˢ (univ : Set (Fin d)).pi (fun _ => Icc 0 M)

theorem compact (d : ℕ) (M : ℝ) : IsCompact (box d M) :=
  isCompact_univ.prod (isCompact_univ_pi fun _ => isCompact_Icc)

theorem bound (h : ∀ i, a i ∈ Icc 0 M) (v : Circle) (c : Continuous φ) :
    ∃ B : ℝ, ∀ l : Fin d → ℕ, ∀ i : ℕ, |trace v a φ l i| ≤ B := by
  let K := box d M
  letI : CompactSpace K := isCompact_iff_compactSpace.mp (compact d M)
  let f : C(K,ℝ) := ⟨fun z => φ z,c.comp continuous_subtype_val⟩
  refine ⟨‖f‖,fun l i => ?_⟩
  let w := Windows.read l (WindowLaw.directions v) a i
  have t : w ∈ K := ⟨mem_univ _,fun _ _ => h _⟩
  simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm ⟨w,t⟩

theorem compare (h : ∀ i, 0 ≤ a i) (v : Circle) (m : Increasing φ) (l : Fin d → ℕ)
    (s n : ℕ) (q : ∀ i ≥ s, a i ≤ b i) :
    sample v a φ l s n ≤ sample v b φ l s n := by
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ (n:ℝ)⁻¹)
  apply Finset.sum_le_sum
  intro i _
  exact m (v * spin (i+s)) (fun j => a (i+s+l j)) (fun j => b (i+s+l j))
    (fun _ => h _) (fun _ => q _ (by omega))

theorem shift (h : ∀ i, a i ∈ Icc 0 M) (v : Circle) (c : Continuous φ)
    (k : ℕ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (l : Fin d → ℕ) (s : ℕ),
      |sample v a φ l s n - sample v a φ l (s+k) n| < ε := by
  obtain ⟨B,b⟩ := bound h v c
  filter_upwards [BlockMath.small B k p] with n t l s
  exact (BlockMath.slide (b l) s k n).trans_lt t

theorem origin (h : WindowLaw.Law v a) (c : Continuous φ) (l : Fin d → ℕ) :
    Tendsto (fun n => sample v a φ l 0 n) atTop (𝓝 (WindowLaw.joint l φ)) :=
  h d l φ c

end SliceOscillations.Extrema.TestBounds
