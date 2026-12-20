import SliceOscillations.Distribution.CompactTests

/-! A finite window may use any prescribed lags, with repetitions
allowed, and retain the direction as an additional coordinate. -/

noncomputable section
set_option maxHeartbeats 420000
namespace SliceOscillations.Distribution.Windows

open Set Function Filter Topology Metric MeasureTheory Measure
open scoped NNReal ENNReal

open Averages.Maximal

variable {X : Type*} [MetricSpace X] {d : ℕ}

def read (l : Fin d → ℕ) (z : ℕ → X) (a : ℕ → ℝ) (n : ℕ) : X × (Fin d → ℝ) :=
  (z n, fun j => a (n + l j))

def gap (l : Fin d → ℕ) (a b : ℕ → ℝ) (n : ℕ) :=
  ∑ j, |a (n + l j) - b (n + l j)|

theorem distance (l : Fin d → ℕ) (z : ℕ → X) (a b : ℕ → ℝ) (n : ℕ) :
    dist (read l z a n) (read l z b n) ≤ gap l a b n := by
  have nn : 0 ≤ gap l a b n := Finset.sum_nonneg fun _ _ => abs_nonneg _
  rw [Prod.dist_eq]
  refine max_le (by simp only [read,dist_self]; exact nn) ((dist_pi_le_iff nn).mpr ?_)
  intro j
  rw [Real.dist_eq]
  exact Finset.single_le_sum (f := fun i => |a (n + l i) - b (n + l i)|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ j)

theorem vanishes (l : Fin d → ℕ) {a b : ℕ → ℝ}
    (h : Tendsto (avg (fun n => |a n - b n|)) atTop (𝓝 0)) :
    Tendsto (avg (gap l a b)) atTop (𝓝 0) :=
  CompactTests.sum Finset.univ (f := fun j n => |a (n+l j) - b (n+l j)|)
    fun j _ => (Shift.iff (fun i => |a i - b i|) (l j) 0).mpr h

theorem track [CompactSpace X] (l : Fin d → ℕ) (z : ℕ → X)
    {a b : ℕ → ℝ} {M : ℝ} (u : ∀ n, a n ∈ Icc 0 M) (v : ∀ n, b n ∈ Icc 0 M)
    (h : Tendsto (avg (fun n => |a n - b n|)) atTop (𝓝 0))
    {φ : X × (Fin d → ℝ) → ℝ} (c : Continuous φ) :
    Tendsto (avg (fun n => |φ (read l z a n) - φ (read l z b n)|)) atTop (𝓝 0) := by
  have k : IsCompact ((univ : Set X) ×ˢ (univ : Set (Fin d)).pi (fun _ => Icc 0 M)) :=
    isCompact_univ.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  exact CompactTests.pass k c (fun _ => ⟨mem_univ _, fun _ _ => u _⟩)
    (fun _ => ⟨mem_univ _, fun _ _ => v _⟩) (distance l z a b) (vanishes l h)

end SliceOscillations.Distribution.Windows
