import CutOverlaps.HistoryTailImage

/-! Entropy at the scale of a stopped prefix. Extend by the fixed
overshoot and distortion to read the entire prefix from a grid cell. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Tail
open Cells Components Phase

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment}

namespace Sep

variable (p : Sep D a)

variable (hol : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)

theorem stop_fixed (n : ℕ) : stationary (p.law hol) (p.stop n).avg := by
  intro S mS
  have h := p.restart_fixed hol n 1 S mS
  simpa only [restart,Draw.avg_append,Draw.avg_unit,Piece.empty_right] using h

theorem stop_wald (n : ℕ) :
    (p.stop n).info = p.rate hol * (p.stop n).avg (p.mean hol) := by
  have h := p.wald hol n 1
  simpa only [restart,Draw.avg_append,Draw.avg_unit,Draw.info_append,Draw.info_unit,
    add_zero,Piece.empty_right] using h

theorem stop_interval (pos : 0 ≤ a) (n : ℕ) :
    p.rate hol * n ≤ (p.stop n).info ∧
      (p.stop n).info ≤ p.rate hol * (n+p.extra+toll D) := by
  have nn := pos.trans (p.rate_ge hol pos)
  rw [p.stop_wald hol]
  refine ⟨mul_le_mul_of_nonneg_left ?_ nn,mul_le_mul_of_nonneg_left ?_ nn⟩
  · calc
      (n:ℝ) = ∑ i, (p.stop n).w i * n := by
        rw [←Finset.sum_mul,Draw.total,one_mul]
      _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        ((p.cost n i).1.trans (p.bounds hol _).1) ((p.stop n).positive i).le
  exact (p.stop n).avg_le fun i =>
    (p.bounds hol _).2.trans (add_le_add_left (p.cost n i).2 _)

theorem level_upper (n : ℕ) : level (p.law hol) n ≤ (p.stop n).info + three := by
  let q := p.stop n
  have mp := Draw.preserved (p.law hol) q (p.stop_fixed hol n)
  rw [←Draw.price,←record q.ν (p.law hol)]
  refine charge_level mp ?_
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  change j = i at h
  subst j
  exact (span _ _ _).trans (tolerance_anti (p.cost n i).1)

theorem level_lower (slack : n+p.extra+toll D < (m:ℝ)) :
    (p.stop n).info ≤ level (p.law hol) m := by
  let q := p.stop n
  have mp := Draw.preserved (p.law hol) q (p.stop_fixed hol n)
  rw [←Draw.price,←record q.ν (p.law hol),level,←pull mp]
  apply H_mono
  rintro ⟨i,x⟩ ⟨j,y⟩ h
  change j = i
  by_contra ne
  have low := p.stop_gap n i j (Ne.symm ne) x y
  have high := bin_dist (x := (q.piece i).act x) (y := (q.piece j).act y) (n := m) h
  have strict : period m < tolerance (n+p.extra+toll D) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg slack)
  exact strict.not_ge (low.trans high)

theorem level_rate (pos : 0 ≤ a) (n : ℕ) :
    |level (p.law hol) n - p.rate hol * n| ≤
      p.rate hol * (⌈p.extra+toll D⌉₊+1:ℝ) + three := by
  let j := ⌈p.extra+toll D⌉₊+1
  have gap : p.extra+toll D < (j:ℝ) := by
    unfold j
    rw [Nat.cast_add,Nat.cast_one]
    exact (Nat.le_ceil _).trans_lt (lt_add_one _)
  have nn := pos.trans (p.rate_ge hol pos)
  have high := p.level_upper hol n
  have top := (p.stop_interval hol pos n).2
  change _ ≤ p.rate hol * ((⌈p.extra+toll D⌉₊:ℝ)+1) + three
  rw [←Nat.cast_one (R := ℝ),← Nat.cast_add]
  refine abs_sub_le_iff.mpr ⟨?_,?_⟩
  · linarith only [top,high,mul_le_mul_of_nonneg_left gap.le nn]
  · by_cases enough : j ≤ n
    · have close : ((n-j:ℕ):ℝ) + p.extra + toll D < n := by
        rw [Nat.cast_sub enough]
        linarith only [gap]
      have h := (p.stop_interval hol pos (n-j)).1.trans (p.level_lower hol close)
      rw [Nat.cast_sub enough] at h
      linarith only [h,three_nonneg]
    have h : 0 ≤ level (p.law hol) n := entropy_nonneg _ MeasurableSet.univ _ _
    have le : (n:ℝ) ≤ j := Nat.cast_le.mpr (lt_of_not_ge enough).le
    linarith only [h,mul_le_mul_of_nonneg_left le nn,three_nonneg]

end Sep
end CutOverlaps.History.Tail
