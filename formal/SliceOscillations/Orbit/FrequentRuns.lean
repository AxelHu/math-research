import SliceOscillations.Orbit.VanishingWindows

/-! Every finite near-zero pattern returns with positive lower density,
uniformly across linear ranges of starting indices. The initial direction may be prescribed. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Orbit.FrequentRuns

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Distribution WindowLaw VanishingWindows Averages.Maximal

variable {d : ℕ} {a : ℕ → ℝ} {v : Circle}

def near (l : Fin d → ℕ) (v : Circle) (a : ℕ → ℝ) (u : Circle) (ε : ℝ) :=
  {i : ℕ | dist (v * spin i) u < ε ∧ ∀ j, |a (i+l j)| < ε}

def indicator (l : Fin d → ℕ) (v : Circle) (a : ℕ → ℝ) (u : Circle) (ε : ℝ) :=
  (near l v a u ε).indicator (fun _ => (1:ℝ))

theorem from_ball {l : Fin d → ℕ} {u : Circle} {ε : ℝ} (p : 0 < ε)
    {i : ℕ} (h : dist (Windows.read l (directions v) a i) (u,0) < ε) :
    i ∈ near l v a u ε := by
  rw [Prod.dist_eq,max_lt_iff] at h
  refine ⟨h.1,fun j => ?_⟩
  have b := (dist_pi_lt_iff p).mp h.2 j
  simpa only [Windows.read,Real.dist_eq,Pi.zero_apply,sub_zero] using b

theorem lower (l : Fin d → ℕ) (u : Circle) {ε : ℝ} (p : 0 < ε) (i : ℕ) :
    bump u ε (Windows.read l (directions v) a i) ≤ indicator l v a u ε i := by
  by_cases m : i ∈ near l v a u ε
  · rw [indicator,Set.indicator_of_mem m]
    exact bounded _ p _
  rw [indicator,Set.indicator_of_notMem m]
  apply max_le le_rfl
  exact sub_nonpos.mpr ((one_le_div p).mpr (le_of_not_gt fun b => m (from_ball p b)))

theorem density (h : GrowingWindows.Law v a) (l : Fin d → ℕ) (u : Circle)
    {ε : ℝ} (p : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ A : ℕ, ∀ᶠ n in atTop, ∀ s ≤ A*n,
      c < avg (fun i => indicator l v a u ε (i+s)) n := by
  let L := joint l (bump u ε)
  have q : 0 < L/2 := half_pos (positive l u p)
  refine ⟨L/2,q,fun A => ?_⟩
  filter_upwards [h d (bump u ε) (VanishingWindows.continuous _ _) (A+1) _ q,
    eventually_ge_atTop (Finset.univ.sup l)] with n t b s m
  have valid (j : Fin d) : s+l j ≤ (A+1)*n := by
    rw [Nat.add_mul,one_mul]
    exact Nat.add_le_add m (le_trans (Finset.le_sup (f := l) (Finset.mem_univ j)) b)
  have e : -(L/2) < ContinuousWindows.sample v a (bump u ε) l s n - L :=
    (abs_lt.mp (t l s valid)).1
  have a' : L/2 < ContinuousWindows.sample v a (bump u ε) l s n := by linarith
  apply lt_of_lt_of_le a'
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (fun i _ => lower l u p (i+s))) (by positivity)

theorem returns (h : GrowingWindows.Law v a) (l : Fin d → ℕ) (u : Circle)
    {ε : ℝ} (p : 0 < ε) (L : ℕ) :
    ∃ s ≥ L, s ∈ near l v a u ε := by
  obtain ⟨c,q,b⟩ := density h l u p
  obtain ⟨n,m,z⟩ := ((b 1).and (eventually_ge_atTop L)).exists
  have g := m L (by simpa using z)
  by_contra! bad
  have e (i : ℕ) : indicator l v a u ε (i+L) = 0 :=
    Set.indicator_of_notMem (bad _ (Nat.le_add_left _ _)) _
  simp only [avg,e,Finset.sum_const_zero,mul_zero] at g
  exact (not_lt_of_ge q.le) g

theorem long (h : GrowingWindows.Law v a) (n L : ℕ) (u : Circle)
    {ε : ℝ} (p : 0 < ε) :
    ∃ s ≥ L, dist (v * spin s) u < ε ∧ ∀ j < n, |a (s+j)| < ε := by
  obtain ⟨s,m,z⟩ := returns h (fun j : Fin n => j.val) u p L
  exact ⟨s,m,z.1,fun j w => z.2 ⟨j,w⟩⟩

end SliceOscillations.Orbit.FrequentRuns
