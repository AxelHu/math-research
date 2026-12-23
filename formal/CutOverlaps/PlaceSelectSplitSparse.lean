import CutOverlaps.PlaceSelectSplitDepth

noncomputable section
open Set Metric Filter Topology MeasureTheory MobiusOverlaps.Cuts
open CutOverlaps CutOverlaps.Components CutOverlaps.Phase
open scoped Classical
namespace CutOverlaps.History.Sets

variable {A : Type*} {φ : A → ℂ → ℂ} {K I V Ω : Set ℂ} {n m k l : ℕ}

namespace Split
open Cells DistinctPressure DistinctPressure.PacketGain
variable {F : RealMultipliers.OpenFamily Ω φ} {D : ℝ} {i : A} {r : ℂ}
    [Fintype A] {d : Disks.Ground F K D I V i r}
    {a b c δ e t : ℝ} {x y : ℂ}

local notation "run" => RealMultipliers.word φ

variable {s : ℕ} {T R : Test A}

open Angles

variable {μ ν : Measure K} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {u N : ℕ} {ξ : ℝ}

def Sparse (d : Disks.Ground F K D I V i r) (ν : Measure K) (δ e : ℝ) : Prop :=
  ∀ {S : Set K} {u N : ℕ} {B : ℝ}, MeasurableSet S →
    Cover d S u (u+N) B → 1 ≤ B → ν.real S ≤ B*tolerance (δ*N-e)

theorem Tape.sparse (h : Tape d n (a*n) k c T) (fixed : stationary d.base.core μ T)
    (hn : 0 < n) (hk : 0 < k) (pos : 0 ≤ a) (small : a ≤ 2)
    (localFee : tax d + reach d+1 ≤ n) (nn : 0 ≤ ξ) (fee : c ≤ ξ*(k*n)) :
    Sparse d μ (a-2*ξ) (6*c+10*n) := by
  intro S u N B mS cov big
  have tiny : loss φ I [] ≤ c+tax d := by
    rw [empty d]
    exact add_nonneg h.extra (tax_nn _)
  rw [←sub_sub]
  exact h.estimate fixed mS cov big hn hk pos small localFee nn fee [] tiny

theorem Tape.shifted {Y : Type} [MeasurableSpace Y] [MeasurableSingletonClass Y]
    [Fintype Y] (ρ : Measure Y) [IsProbabilityMeasure ρ] (P : Y → List A)
    (h : Tape d n (a*n) k c T) (fixed : stationary d.base.core μ T)
    (hn : 0 < n) (hk : 0 < k) (pos : 0 ≤ a) (small : a ≤ 2)
    (localFee : tax d + reach d+1 ≤ n) (nn : 0 ≤ ξ) (fee : c ≤ ξ*(k*n))
    (short : ∀ i, loss φ I (P i) ≤ c+tax d) :
    Sparse d (image d.base.core ρ P μ) (a-2*ξ) (6*c+10*n) := by
  intro S u N B mS cov big
  rw [image_real _ _ _ _ mS,←sub_sub]
  unfold expect
  refine (Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
    (h.estimate fixed mS cov big hn hk pos small localFee nn fee (P i) (short i))
    (measureReal_nonneg (μ := ρ) (s := {i})))).trans_eq ?_
  rw [← Finset.sum_mul]
  simp

omit [IsProbabilityMeasure ν] in
theorem Sparse.power (h : Sparse d ν δ e) (v : ℕ) (x : ℂ) :
    ν.real {z : K | dist (z:ℂ) x ≤ period v} ≤ tolerance (δ*v-e) := by
  have cov : Cover d {z : K | dist (z:ℂ) x ≤ period v} 0 (0+v) 1 := by
    rw [Nat.zero_add]
    exact (ball_narrow x v).cover d
  have le := h (measurable_subtype_coe measurableSet_closedBall) cov le_rfl
  rwa [one_mul] at le

theorem Sparse.rare (h : Sparse d ν δ e) (u N n : ℕ) (pos : 0 ≤ δ*N-e-n) :
    ν.real (heavy ν (bins K (u+N)) (bins K u) (δ*N-e-n)) ≤ 9*period n := by
  have big : 1 ≤ 9*(2:ℝ)^(δ*N-e-n) :=
    one_le_mul_of_one_le_of_one_le (by norm_num)
      (Real.one_le_rpow (by norm_num) pos)
  refine (h (heavy_measurable _ _ _ _) (heavy_cover d ν u (u+N) _) big).trans_eq ?_
  rw [mul_assoc,tolerance,← Real.rpow_add (by norm_num : (0:ℝ) < 2),
    show δ*N-e-n + -(δ*N-e) = -(n:ℝ) by ring]
  rfl

end Split

end CutOverlaps.History.Sets
