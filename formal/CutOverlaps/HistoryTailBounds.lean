import CutOverlaps.HistoryTailReady

/-! Uniform estimates for the actual source and a bounded independent
exterior word. The same window length works at all starting levels. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Tail
open Cells Components Phase

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k l : ℕ} {a b c d e t : ℝ}
    {D : Distortion.Data G.map Line.segment}

variable {C L N : ℕ} {θ β : ℝ} {q : Source K}

theorem Upper.shift {μ : Measure unitInterval} [IsProbabilityMeasure μ]
    (h : Upper μ d b e) (nn : 0 ≤ d+b)
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (ν : Measure A) [IsProbabilityMeasure ν] (P : A → Piece G)
    (short : ∀ i, charge D (P i) ≤ m) :
    Upper (image ν P μ) d b (e+(d+b)*m+2*Dictionary.price ν P+2*three) := by
  intro u N
  let l := u+N-(u-m)
  have eq : (u-m)+l = u+N := Nat.add_sub_of_le (by omega)
  have hi := h (u-m) l
  rw [eq] at hi
  have size : (l:ℝ) ≤ N + (m:ℝ) := by
    exact_mod_cast (show l ≤ N+m by unfold l; omega)
  linarith only [hi,image_upper ν P μ (u+N),image_lower ν P μ D short u,
    mul_le_mul_of_nonneg_left size nn]

namespace Ready
variable (h : Ready D n k C a (dimH K).toReal) {r : Original G q}
    (body : Realization D r n k C a) (compact : IsCompact K) (live : K.Nonempty)
include h body compact live

theorem upper :
    Upper q.seedLaw (dimH K).toReal (3*ratio C k) (16*C*n) := by
  let δ := 3*ratio C k
  have nn : 0 ≤ δ := mul_nonneg (by norm_num) (ratio_nn _ _)
  have pos : 0 < k*n := Nat.mul_pos h.depth h.long
  have step (u : ℕ) : level q.seedLaw (u+k*n) ≤
      level q.seedLaw u + ((dimH K).toReal+δ)*(k*n:ℕ) := by
    have high := base_increment (v := k*n) (c := (C:ℝ)*n) D r compact live
      (fun i => by rw [Nat.cast_mul]; exact body.low i)
      (fun i => by rw [Nat.cast_mul]; exact body.high i) h.small u
    rw [Nat.cast_mul] at high ⊢
    unfold δ
    linarith only [high,payment n C h.depth,h.toll_le,h.three_le,h.cost]
  refine ((h.floor (h.sparse body)).upper nn pos step).weaken ?_
  rw [Nat.cast_mul]
  linarith only [payment n C h.depth]

theorem shifted_upper {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (ν : Measure A) [IsProbabilityMeasure ν] (P : A → Piece G)
    (short : ∀ i, charge D (P i) ≤ C*n) (price : Dictionary.price ν P ≤ C*n) :
    Upper (image ν P q.seedLaw) (dimH K).toReal (3*ratio C k) (22*C*n) := by
  have nn := add_nonneg h.nonnegative (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) (ratio_nn C k))
  have fee : ∀ i, charge D (P i) ≤ ((C*n:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    exact short
  refine ((h.upper body compact live).shift nn ν P fee).weaken ?_
  rw [Nat.cast_mul]
  have high : (dimH K).toReal + 3*ratio C k ≤ 2 := by linarith only [h.small,h.tight]
  linarith only [mul_le_mul_of_nonneg_right high
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) C) (Nat.cast_nonneg n)),h.three_le,h.cost,price]

end Ready

def Lists (μ : Measure unitInterval) (N : ℕ) (θ β : ℝ) :=
  Nonempty (Probe.ShortTails μ (fun x => x.val) N ⌊(2:ℝ)^(θ*N)⌋₊ β)

theorem retain {μ : Measure unitInterval} [IsProbabilityMeasure μ]
    (low : WindowFloor μ d (3*ratio C k) (10*C*n))
    (high : Upper μ d (3*ratio C k) (22*C*n))
    (positive : 0 < N) (hk : 0 < k) (large : L ≤ k) (len : L*n ≤ N)
    (wide : d < θ) (room : 38*(C:ℝ) ≤ β/2*(θ-d)*L) (pL : 0 < L) :
    Lists μ N θ β := by
  refine low.lists high positive wide ?_
  have el : (L:ℝ) ≤ k := by exact_mod_cast large
  have long : (L:ℝ)*n ≤ N := by exact_mod_cast len
  have fee : (L:ℝ)*ratio C k ≤ C := by
    rw [ratio,←mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (L:ℝ)]
    exact mul_le_mul_of_nonneg_left el (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < L by positivity)
  linarith only [mul_le_mul_of_nonneg_right room (Nat.cast_nonneg (α := ℝ) N),
    mul_le_mul_of_nonneg_right fee (Nat.cast_nonneg (α := ℝ) N),
    mul_le_mul_of_nonneg_left long (Nat.cast_nonneg (α := ℝ) C)]

end CutOverlaps.History.Tail
