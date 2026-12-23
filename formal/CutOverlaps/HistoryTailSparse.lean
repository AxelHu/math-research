import CutOverlaps.HistoryTailDepth

/-! The same covering test works before and after an independent
prefix with bounded cost. It gives a power bound at zero and bounds
the exceptional probability of overly likely children at every level. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Tail
open Cells Components Phase

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment}

variable {s : ℕ} {T R : Test G}

open Angles

variable {μ ν : Measure unitInterval} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {u N : ℕ} {ξ : ℝ}

def Sparse (G : Generators σ) (ν : Measure unitInterval) (d e : ℝ) : Prop :=
  ∀ {S : Set unitInterval} {u N : ℕ} {B : ℝ}, MeasurableSet S →
    Cover (G := G) S u (u+N) B → 1 ≤ B → ν.real S ≤ B*tolerance (d*N-e)

theorem Tape.sparse (h : Tape D n (a*n) k c T) (fixed : stationary μ T)
    (hn : 0 < n) (hk : 0 < k) (pos : 0 ≤ a) (small : a ≤ 1)
    (localFee : toll D ≤ n) (nn : 0 ≤ ξ) (fee : c ≤ ξ*(k*n)) :
    Sparse G μ (a-ξ) (3*c+5*n) := by
  intro S u N B mS cov big
  have tiny : (Piece.empty G).cost ≤ c+toll D := by
    rw [empty_cost]
    exact add_nonneg h.extra (toll_nn _)
  rw [←sub_sub]
  exact h.estimate fixed mS cov big hn hk pos small localFee nn fee (Piece.empty G) tiny

theorem Tape.shifted {A : Type} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] (ρ : Measure A) [IsProbabilityMeasure ρ] (P : A → Piece G)
    (h : Tape D n (a*n) k c T) (fixed : stationary μ T)
    (hn : 0 < n) (hk : 0 < k) (pos : 0 ≤ a) (small : a ≤ 1)
    (localFee : toll D ≤ n) (nn : 0 ≤ ξ) (fee : c ≤ ξ*(k*n))
    (short : ∀ i, (P i).cost ≤ c+toll D) :
    Sparse G (image ρ P μ) (a-ξ) (3*c+5*n) := by
  intro S u N B mS cov big
  rw [image_real _ _ _ mS,←sub_sub]
  unfold expect
  refine (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
    (h.estimate fixed mS cov big hn hk pos small localFee nn fee (P i) (short i))
    (measureReal_nonneg (μ := ρ) (s := {i})))).trans_eq ?_
  rw [← Finset.sum_mul]
  simp

omit [IsProbabilityMeasure ν] in
theorem Sparse.power (h : Sparse G ν d e) (v : ℕ) (x : ℝ) :
    ν.real {z : unitInterval | (z:ℝ) ∈ Icc x (x+period v)} ≤ (2:ℝ)^(-d*v+e) := by
  have cov : Cover (G := G) {z : unitInterval | (z:ℝ) ∈ Icc x (x+period v)}
      0 (0+v) 1 := by
    rw [Nat.zero_add]
    exact (icc_narrow x v).cover G
  have le := h (measurable_subtype_coe measurableSet_Icc) cov le_rfl
  rw [one_mul,tolerance,neg_sub] at le
  rw [show -d*v+e = e-d*v by ring]
  exact le

theorem Sparse.rare (h : Sparse G ν d e) (u N n : ℕ) (pos : 0 ≤ d*N-e-n) :
    ν.real (heavy ν (bins (u+N)) (bins u) (d*N-e-n)) ≤ 3*period n := by
  have big : 1 ≤ 3*(2:ℝ)^(d*N-e-n) :=
    one_le_mul_of_one_le_of_one_le (by norm_num)
      (Real.one_le_rpow (by norm_num) pos)
  refine (h (heavy_measurable _ _ _ _) (heavy_cover G ν u (u+N) _) big).trans_eq ?_
  rw [mul_assoc,tolerance,← Real.rpow_add (by norm_num : (0:ℝ) < 2),
    show d*N-e-n + -(d*N-e) = -(n:ℝ) by ring]
  rfl

end CutOverlaps.History.Tail
