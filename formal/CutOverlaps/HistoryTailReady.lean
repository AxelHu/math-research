import CutOverlaps.HistoryTailExterior

/-! Bookkeeping with a common integer charge C per block length n.
The number k of separated stages and all constants are chosen before n. -/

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

def ratio (C k : ℕ) := (C:ℝ)/k

structure Ready (D : Distortion.Data G.map Line.segment)
    (n k C : ℕ) (a d : ℝ) : Prop where
  base : 1 ≤ C
  depth : 0 < k
  long : 0 < n
  pos : 0 ≤ a
  approx : d ≤ a+ratio C k
  below : a ≤ d
  small : d ≤ 1
  toll_le : toll D ≤ n
  three_le : three ≤ n
  rare : 3*period n ≤ ratio C k
  tight : 3*ratio C k ≤ 1

structure Realization (D : Distortion.Data G.map Line.segment) (r : Original G q)
    (n k C : ℕ) (a : ℝ) : Prop where
  tape : Tape D n (a*n) k (C*n) (draw r)
  low : ∀ i, k*(n:ℝ) ≤ (r.piece i).cost
  high : ∀ i, (r.piece i).cost ≤ k*n + C*n

theorem ratio_nn (C k : ℕ) : 0 ≤ ratio C k := by unfold ratio; positivity

theorem payment (n C : ℕ) (hk : 0 < k) : ratio C k*(k*n) = (C:ℝ)*n := by
  rw [ratio,←mul_assoc,div_mul_cancel₀ _ (by positivity)]

namespace Ready
variable (h : Ready D n k C a d)
include h

omit [Fintype σ] [Nonempty σ] in
theorem one : 1 ≤ C*(n:ℝ) := by exact_mod_cast Nat.mul_pos h.base h.long

omit [Fintype σ] [Nonempty σ] in
theorem cost : (n:ℝ) ≤ C*(n:ℝ) :=
  le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast h.base)

omit [Fintype σ] [Nonempty σ] in
theorem nonnegative : 0 ≤ d := h.pos.trans h.below

theorem sparse {r : Original G q} (body : Realization D r n k C a) :
    Sparse G q.seedLaw (a-ratio C k) (3*(C*n)+5*n) :=
  body.tape.sparse (fixed r) h.long h.depth h.pos (h.below.trans h.small)
    h.toll_le (ratio_nn _ _) (payment n C h.depth).symm.le

theorem floor {μ : Measure unitInterval} [IsProbabilityMeasure μ]
    (sparse : Sparse G μ (a-ratio C k) (3*(C*n)+5*n)) :
    WindowFloor μ d (3*ratio C k) (10*C*n) := by
  have le := (sub_le_self a (ratio_nn C k)).trans h.below
  intro u N
  refine (sparse.lower (le.trans h.small) (by positivity) le h.rare u N).mono le_rfl ?_
  linarith only [mul_le_mul_of_nonneg_right h.approx (Nat.cast_nonneg (α := ℝ) N),
    h.cost,h.one]

theorem shifted {r : Original G q} (body : Realization D r n k C a)
    {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    (ν : Measure A) [IsProbabilityMeasure ν] (P : A → Piece G)
    (short : ∀ i, charge D (P i) ≤ C*n) :
    WindowFloor (image ν P q.seedLaw) d (3*ratio C k) (10*C*n) := by
  refine h.floor (body.tape.shifted ν P (fixed r) h.long h.depth h.pos
    (h.below.trans h.small) h.toll_le (ratio_nn _ _) (payment n C h.depth).symm.le ?_)
  exact fun i => ((cost_le_charge D _).trans (short i)).trans
    (le_add_of_nonneg_right (toll_nn D))

theorem power {r : Original G q} (body : Realization D r n k C a)
    (ample : d = 0 ∨ 4*ratio C k ≤ d) (v : ℕ) (x : ℝ) :
    q.seedLaw.real {z : unitInterval | (z:ℝ) ∈ Icc x (x+period v)} ≤
      (2:ℝ)^(-d/2*v+8*C*n) := by
  rcases ample with zero | room
  · refine ((measureReal_mono (μ := q.seedLaw) (subset_univ _)).trans_eq probReal_univ).trans ?_
    apply Real.one_le_rpow (by norm_num)
    rw [zero]
    simp only [neg_zero,zero_div,zero_mul,zero_add]
    positivity
  refine (Sparse.power (h.sparse body) v x).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have margin : d/2 ≤ a-ratio C k := by linarith only [h.approx,room]
  linarith only [mul_le_mul_of_nonneg_right margin (Nat.cast_nonneg (α := ℝ) v),h.cost]

end Ready
end CutOverlaps.History.Tail
