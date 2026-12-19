import Mathlib.MeasureTheory.Measure.Sub
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith

/-! A sequence of probability measures with summable balanced transfers.
The limit is constructed explicitly by subtracting a dominated finite
measure. The tail identity gives estimates uniform over all events. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open MeasureTheory Finset Filter Topology
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X]

/-- At step n remove mass A n and add mass B n. -/
structure Transfer (p : ℕ → ProbabilityMeasure X) (A B : ℕ → Measure X) : Prop where
  step : ∀ n, (p (n + 1) : Measure X) + A n = (p n : Measure X) + B n
  equal : ∀ n, A n Set.univ = B n Set.univ
  finite : ∑' n, A n Set.univ ≠ ∞

namespace Transfer

def tail (A : ℕ → Measure X) (n : ℕ) : Measure X := Measure.sum fun k => A (k + n)

private theorem scalar_split (f : ℕ → ℝ≥0∞) (n : ℕ) :
    (∑ k ∈ range n, f k) + (∑' k, f (k + n)) = ∑' k, f k := by
  rw [ENNReal.tsum_eq_iSup_nat (f := fun k => f (k + n)), ENNReal.add_iSup,
    ENNReal.tsum_eq_iSup_nat' (f := f) (tendsto_add_atTop_nat n)]
  apply iSup_congr
  intro m
  rw [Nat.add_comm m n, sum_range_add]
  exact congrArg (_ + ·) (sum_congr rfl fun k _ => congrArg f (Nat.add_comm k n))

theorem split (A : ℕ → Measure X) (n : ℕ) :
    (∑ k ∈ range n, A k) + tail A n = Measure.sum A := by
  refine Measure.ext fun s hs => ?_
  have hp := Measure.finset_sum_apply (range n) A s
  have ht : tail A n s = ∑' k, A (k + n) s := Measure.sum_apply (fun k => A (k + n)) hs
  calc
    _ = (∑ k ∈ range n, A k) s + tail A n s := Measure.add_apply _ _ _
    _ = (∑ k ∈ range n, A k s) + (∑' k, A (k + n) s) := congrArg₂ (· + ·) hp ht
    _ = ∑' k, A k s := scalar_split (fun k => A k s) n
    _ = _ := (Measure.sum_apply A hs).symm

theorem tail_le (A : ℕ → Measure X) (n : ℕ) : tail A n ≤ Measure.sum A := by
  rw [← split A n]
  exact Measure.le_add_left le_rfl

theorem prefix_le (A : ℕ → Measure X) (n : ℕ) : ∑ k ∈ range n, A k ≤ Measure.sum A := by
  rw [← split A n]
  exact Measure.le_add_right le_rfl

variable {p : ℕ → ProbabilityMeasure X} {A B : ℕ → Measure X} (h : Transfer p A B)

include h

theorem telescope (n : ℕ) :
    (p n : Measure X) + (∑ k ∈ range n, A k) =
      (p 0 : Measure X) + (∑ k ∈ range n, B k) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, sum_range_succ, add_comm _ (A n), ← add_assoc, h.step,
      add_right_comm, ih, add_assoc]

theorem dominated : Measure.sum A ≤ (p 0 : Measure X) + Measure.sum B := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [Measure.sum_apply _ hs]
  apply ENNReal.tsum_le_of_sum_range_le
  intro n
  rw [← Measure.finset_sum_apply]
  have hl : ∑ k ∈ range n, A k ≤ (p 0 : Measure X) + ∑ k ∈ range n, B k := by
    rw [← h.telescope]
    exact Measure.le_add_left le_rfl
  exact (hl.trans (add_le_add le_rfl (prefix_le B n))) s

theorem sumA_finite : IsFiniteMeasure (Measure.sum A) := by
  constructor
  rw [Measure.sum_apply _ MeasurableSet.univ]
  exact lt_top_iff_ne_top.mpr h.finite

theorem sum_equal : Measure.sum A Set.univ = Measure.sum B Set.univ := by
  rw [Measure.sum_apply _ MeasurableSet.univ, Measure.sum_apply _ MeasurableSet.univ]
  exact tsum_congr h.equal

theorem sumB_finite : IsFiniteMeasure (Measure.sum B) := by
  haveI := h.sumA_finite
  constructor
  rw [← h.sum_equal]
  exact measure_lt_top _ _

theorem tailA_finite (n : ℕ) : IsFiniteMeasure (tail A n) := by
  haveI := h.sumA_finite
  exact ⟨(tail_le A n Set.univ).trans_lt (measure_lt_top _ _)⟩

theorem tailB_finite (n : ℕ) : IsFiniteMeasure (tail B n) := by
  haveI := h.sumB_finite
  exact ⟨(tail_le B n Set.univ).trans_lt (measure_lt_top _ _)⟩

theorem tail_equal (n : ℕ) : tail A n Set.univ = tail B n Set.univ := by
  rw [tail, tail, Measure.sum_apply _ MeasurableSet.univ, Measure.sum_apply _ MeasurableSet.univ]
  exact tsum_congr fun k => h.equal (k + n)

/-- Explicit limiting measure with the exact residual transfers. -/
theorem limit_exists :
    ∃ ν : ProbabilityMeasure X, ∀ n,
      (ν : Measure X) + tail A n = (p n : Measure X) + tail B n := by
  haveI := h.sumA_finite
  haveI := h.sumB_finite
  let m := (p 0 : Measure X) + Measure.sum B - Measure.sum A
  have he : m + Measure.sum A = (p 0 : Measure X) + Measure.sum B :=
    Measure.sub_add_cancel_of_le h.dominated
  have hm : IsProbabilityMeasure m := by
    constructor
    have hh := congrArg (fun ν : Measure X => ν Set.univ) he
    dsimp only at hh
    rw [Measure.add_apply, Measure.add_apply, measure_univ (μ := (p 0 : Measure X)), ← h.sum_equal] at hh
    exact (ENNReal.add_left_inj (measure_ne_top (Measure.sum A) Set.univ)).mp hh
  refine ⟨⟨m, hm⟩, fun n => ?_⟩
  let u := ∑ k ∈ range n, A k
  haveI : IsFiniteMeasure u := ⟨(prefix_le A n Set.univ).trans_lt (measure_lt_top _ _)⟩
  have hh : (m + tail A n) + u = ((p n : Measure X) + tail B n) + u := by
    calc
      _ = m + Measure.sum A := by
        rw [← split A n]
        unfold u
        rw [add_assoc, add_comm (tail A n)]
      _ = _ := he
      _ = _ := by
        rw [← split B n, ← add_assoc, ← h.telescope]
        unfold u
        rw [add_right_comm]
  have hcancel := congrArg (fun ν : Measure X => ν - u) hh
  simpa only [Measure.add_sub_cancel] using hcancel

theorem tail_tendsto : Tendsto (fun n => (tail A n).real Set.univ) atTop (𝓝 0) := by
  have hl : Tendsto (fun n => tail A n Set.univ) atTop (𝓝 0) := by
    simp only [tail, Measure.sum_apply _ MeasurableSet.univ]
    exact ENNReal.tendsto_sum_nat_add (fun n => A n Set.univ) h.finite
  simpa only [measureReal_def, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hl

theorem event_bound {ν : ProbabilityMeasure X} {n : ℕ}
    (he : (ν : Measure X) + tail A n = (p n : Measure X) + tail B n) (s : Set X) :
    |(p n : Measure X).real s - (ν : Measure X).real s| ≤ (tail A n).real Set.univ := by
  haveI := h.tailA_finite n
  haveI := h.tailB_finite n
  have hh := congrArg (fun μ : Measure X => μ.real s) he
  dsimp only at hh
  rw [measureReal_add_apply, measureReal_add_apply] at hh
  have ht : (tail A n).real Set.univ = (tail B n).real Set.univ := by
    rw [measureReal_def, measureReal_def, h.tail_equal]
  have hA : (tail A n).real s ≤ (tail A n).real Set.univ :=
    measureReal_mono (Set.subset_univ s)
  have hB : (tail B n).real s ≤ (tail B n).real Set.univ :=
    measureReal_mono (Set.subset_univ s)
  rw [abs_le]
  constructor <;> linarith [(show 0 ≤ (tail A n).real s from ENNReal.toReal_nonneg),
    (show 0 ≤ (tail B n).real s from ENNReal.toReal_nonneg)]

end Transfer

end AnalyticSpectrum.Uncross
