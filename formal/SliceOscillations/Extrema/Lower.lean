import SliceOscillations.Extrema.TestBounds

/-! The lower endpoint is the angular average at the zero vector.
Arbitrarily long low runs put the block mean near this endpoint for
every lag tuple, with no restriction on how late the block begins. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Extrema.Lower

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution Orbit Averages.Maximal Approximation ContinuousWindows TestBounds

variable {d : ℕ} {a : ℕ → ℝ} {v : Circle} {φ : Test d} {M : ℝ}

def flat (φ : Test d) := ErgodicMean.mean volume (fun z => φ (e z,0))

theorem zero (v : Circle) (c : Continuous φ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (l : Fin d → ℕ) (s : ℕ),
      |sample v 0 φ l s n - flat φ| < ε := by
  obtain ⟨x,rfl⟩ := e.surjective v
  exact ContinuousWindows.uniform x (g := fun _ => 0) continuous_const c p

theorem lower (h : ∀ i, 0 ≤ a i) (v : Circle) (c : Continuous φ) (m : Increasing φ)
    {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (l : Fin d → ℕ) (s : ℕ), flat φ - ε < sample v a φ l s n := by
  filter_upwards [zero v c p] with n g l s
  have b := TestBounds.compare (a := (0:ℕ → ℝ)) (b := a)
    (fun _ => le_rfl) v m l s n (fun i _ => h i)
  exact lt_of_lt_of_le (by linarith [(abs_lt.mp (g l s)).1]) b

theorem near (h : ∀ i, a i ∈ Icc 0 M) (c : Continuous φ) (v : Circle)
    {ε : ℝ} (p : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (l : Fin d → ℕ) (s n : ℕ), 0 < n →
      (∀ i < n, ∀ j, |a (i+s+l j)| < δ) →
        |sample v a φ l s n - sample v 0 φ l s n| ≤ ε := by
  obtain ⟨δ,t,r⟩ := Metric.uniformContinuousOn_iff.mp
    ((compact d M).uniformContinuousOn_of_continuous c.continuousOn) ε p
  refine ⟨δ,t,fun l s n b u => ?_⟩
  let x := fun i => Windows.read l (WindowLaw.directions v) a (i+s)
  let y := fun i => Windows.read l (WindowLaw.directions v) 0 (i+s)
  have eq (i : ℕ) (q : i ∈ Finset.range n) : |φ (x i) - φ (y i)| ≤ ε := by
    rw [← Real.dist_eq]
    apply le_of_lt
    refine r (x i) ⟨mem_univ _,fun _ _ => h _⟩ (y i)
      ⟨mem_univ _,fun _ _ => ⟨le_rfl,(h 0).1.trans (h 0).2⟩⟩ ?_
    rw [Prod.dist_eq,max_lt_iff]
    refine ⟨?_,(dist_pi_lt_iff t).mpr fun j => ?_⟩
    · simp only [x,y,Windows.read,dist_self]; exact t
    simpa only [x,y,Windows.read,Pi.zero_apply,Real.dist_eq,sub_zero] using
      u i (Finset.mem_range.mp q) j
  have f := Finset.sum_le_sum (s := Finset.range n) eq
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at f
  exact (AverageBound.absolute (fun i => φ (x i)) (fun i => φ (y i)) n).trans
    ((mul_le_mul_of_nonneg_left f (by positivity : 0 ≤ (n:ℝ)⁻¹)).trans_eq
      (inv_mul_cancel_left₀ (by positivity : (n:ℝ) ≠ 0) ε))

theorem attain (h : ∀ i, a i ∈ Icc 0 M) (law : GrowingWindows.Law v a)
    (c : Continuous φ) {ε : ℝ} (p : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (l : Fin d → ℕ) (L : ℕ), ∃ s ≥ L,
      sample v a φ l s n < flat φ + ε := by
  obtain ⟨δ,t,u⟩ := near h c v (half_pos p)
  filter_upwards [zero v c (half_pos p),eventually_gt_atTop 0] with n b m l L
  obtain ⟨s,z,_,w⟩ := FrequentRuns.long law (n + Finset.univ.sup l) L v t
  have small (i : ℕ) (q : i < n) (j : Fin d) : |a (i+s+l j)| < δ := by
    have a' := Finset.le_sup (f := l) (Finset.mem_univ j)
    rw [Nat.add_comm i s,Nat.add_assoc]
    exact w _ (by omega)
  refine ⟨s,z,?_⟩
  linarith [(abs_le.mp (u l s n m small)).2,(abs_lt.mp (b l s)).2]

end SliceOscillations.Extrema.Lower
