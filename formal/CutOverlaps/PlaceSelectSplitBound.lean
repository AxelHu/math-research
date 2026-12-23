import CutOverlaps.PlaceSelectSplitExterior
import CutOverlaps.PlaceSelectSplitRoom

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

variable {C L N : ℕ} {θ β : ℝ} {q : Pack A}

theorem Upper.shift {μ : Measure K} [IsProbabilityMeasure μ]
    (h : Upper μ δ b e) (nn : 0 ≤ δ+b)
    {Y : Type} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (P : Y → List A)
    (short : ∀ i, fee d (P i) ≤ m) :
    Upper (image d.base.core ν P μ) δ b (e+(δ+b)*m+2*Dictionary.price ν P+2*price d) := by
  intro u N
  let l := u+N-(u-m)
  have eq : (u-m)+l = u+N := Nat.add_sub_of_le (by omega)
  have hi := h (u-m) l
  rw [eq] at hi
  have size : (l:ℝ) ≤ N + (m:ℝ) := by
    exact_mod_cast (show l ≤ N+m by unfold l; omega)
  linarith only [hi,image_upper ν P μ d (u+N),image_lower ν P μ d short u,
    mul_le_mul_of_nonneg_left size nn]

namespace Ready
variable (h : Ready d n k C a (dimH K).toReal)
    (body : Batch d n k a (C*n) q.ν q.word)
include h body

theorem upper :
    Upper (q.seedLaw d.base) (dimH K).toReal (5*ratio C k) (28*C*n) := by
  let ξ := 5*ratio C k
  have nn : 0 ≤ ξ := mul_nonneg (by norm_num) (ratio_nn _ _)
  have pos : 0 < k*n := Nat.mul_pos h.depth h.long
  have step (u : ℕ) : level (q.seedLaw d.base) (u+k*n) ≤
      level (q.seedLaw d.base) u + ((dimH K).toReal+ξ)*(k*n:ℕ) := by
    have high := base_increment (v := k*n) (c := (C:ℝ)*n) q d
      (fun i => by rw [Nat.cast_mul]; exact body.low i)
      (fun i => by rw [Nat.cast_mul]; exact body.high i) h.small u
    rw [Nat.cast_mul] at high ⊢
    unfold ξ
    linarith only [high,payment n C h.depth,h.price_le,h.cost]
  refine ((h.floor (h.sparse body)).upper d.base.core.compact nn pos step).weaken ?_
  rw [Nat.cast_mul]
  linarith only [payment n C h.depth]

theorem shifted_upper {Y : Type} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (P : Y → List A)
    (short : ∀ i, fee d (P i) ≤ C*n) (price : Dictionary.price ν P ≤ C*n) :
    Upper (image d.base.core ν P (q.seedLaw d.base)) (dimH K).toReal (5*ratio C k) (35*C*n) := by
  have nn := add_nonneg h.nonnegative (mul_nonneg (by norm_num : (0:ℝ) ≤ 5) (ratio_nn C k))
  have fee : ∀ i, fee d (P i) ≤ ((C*n:ℕ):ℝ) := by
    rw [Nat.cast_mul]
    exact short
  refine ((h.upper body).shift nn ν P fee).weaken ?_
  rw [Nat.cast_mul]
  have high : (dimH K).toReal + 5*ratio C k ≤ 3 := by linarith only [h.small,h.tight]
  linarith only [mul_le_mul_of_nonneg_right high
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) C) (Nat.cast_nonneg n)),h.price_le,h.cost,price]

end Ready

def Lists (μ : Measure K) (N : ℕ) (θ β : ℝ) :=
  Nonempty (Lens.Tails μ (fun x => x.val) N ⌊(2:ℝ)^(θ*N)⌋₊ β)

theorem retain (compact : IsCompact K) {μ : Measure K} [IsProbabilityMeasure μ]
    (low : WindowFloor μ δ (5*ratio C k) (18*C*n))
    (high : Upper μ δ (5*ratio C k) (35*C*n))
    (positive : 0 < N) (hk : 0 < k) (large : L ≤ k) (len : L*n ≤ N)
    (wide : δ < θ) (room : 63*(C:ℝ) ≤ β/2*(θ-δ)*L) (pL : 0 < L) :
    Lists μ N θ β := by
  refine low.lists compact high positive wide ?_
  have el : (L:ℝ) ≤ k := by exact_mod_cast large
  have long : (L:ℝ)*n ≤ N := by exact_mod_cast len
  have fee : (L:ℝ)*ratio C k ≤ C := by
    rw [ratio,←mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (L:ℝ)]
    exact mul_le_mul_of_nonneg_left el (Nat.cast_nonneg _)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < L by positivity)
  linarith only [mul_le_mul_of_nonneg_right room (Nat.cast_nonneg (α := ℝ) N),
    mul_le_mul_of_nonneg_right fee (Nat.cast_nonneg (α := ℝ) N),
    mul_le_mul_of_nonneg_left long (Nat.cast_nonneg (α := ℝ) C)]

end Split

end CutOverlaps.History.Sets
