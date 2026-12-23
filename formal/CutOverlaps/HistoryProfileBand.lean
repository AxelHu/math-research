import CutOverlaps.HistoryProfileMixture

/-! Count the missing levels when a prefix has actual cost in
a bounded interval. No estimate on the cumulative phase is used. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Profile
open Cells Phase Tail

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l c e u v N : ℕ} {a b d δ ε t : ℝ}
    {D : Distortion.Data G.map Line.segment}

variable {w : ℕ}

def band (μ : Measure unitInterval) (J : ℕ) (δ : ℝ) (u n : ℕ) :=
  ∑ v ∈ Finset.Ico u (u+n), gap μ J δ v

variable (ρ : Measure unitInterval)

theorem band_zero (J : ℕ) (δ : ℝ) (n : ℕ) : band ρ J δ 0 n = deficit ρ n J δ := by
  simp only [band,zero_add,Nat.Ico_zero_eq_range,gap,deficit]

theorem band_add (J : ℕ) (δ : ℝ) (u n m : ℕ) :
    band ρ J δ u (n+m) = band ρ J δ u n + band ρ J δ (u+n) m := by
  rw [band,band,band,← Nat.add_assoc,Finset.sum_Ico_consecutive _
    (Nat.le_add_right u n) (Nat.le_add_right (u+n) m)]

theorem band_mono (hn : n ≤ m) : band ρ J δ u n ≤ band ρ J δ u m := by
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => zero_le_gap _ _ _ _)
  exact Finset.Ico_subset_Ico le_rfl (Nat.add_le_add_left hn _)

variable [IsFiniteMeasure ρ]

theorem band_bound (pos : 0 ≤ δ) (J u n : ℕ) : band ρ J δ u n ≤ n*(δ*J) := by
  refine (Finset.sum_le_sum (s := Finset.Ico u (u+n)) (fun v _ => gap_le ρ pos J v)).trans_eq ?_
  simp

theorem band_shift (pos : 0 ≤ δ) (start : u ≤ w) (finish : w ≤ u+c) :
    band ρ J δ u n ≤ c*(δ*J) + band ρ J δ w n := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le start
  refine (band_mono ρ (Nat.le_add_left n d)).trans ?_
  rw [band_add]
  have h : d ≤ c := by omega
  exact add_le_add ((band_bound ρ pos _ _ _).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))) le_rfl

theorem cost_shift (D : Distortion.Data G.map Line.segment) (P U : Piece G)
    (low : (n:ℝ) ≤ U.cost) (high : Tail.charge D U ≤ n+c) :
    ⌈P.cost⌉₊ + n ≤ ⌈(P.join U).cost⌉₊ ∧ ⌈(P.join U).cost⌉₊ ≤ ⌈P.cost⌉₊ + n + c := by
  constructor
  · rw [← Nat.ceil_add_natCast (cost_nn P)]
    exact Nat.ceil_mono ((add_le_add le_rfl low).trans (Piece.cost_lower P U))
  apply Nat.ceil_le.mpr
  simp only [Nat.cast_add]
  unfold Tail.charge toll at high
  linarith only [Nat.le_ceil P.cost,Piece.cost_upper D P U,high]

end CutOverlaps.History.Profile
