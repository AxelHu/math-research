import CutOverlaps.PlaceSelectSplitIncrement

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

def ratio (C k : ℕ) := (C:ℝ)/k

structure Ready (d : Disks.Ground F K D I V i r)
    (n k C : ℕ) (a δ : ℝ) : Prop where
  base : 1 ≤ C
  depth : 0 < k
  long : 0 < n
  pos : 0 ≤ a
  approx : δ ≤ a+ratio C k
  below : a ≤ δ
  small : δ ≤ 2
  toll_le : tax d + reach d + 1 ≤ n
  price_le : price d ≤ n
  rare : 9*period n ≤ ratio C k
  tight : 5*ratio C k ≤ 1

theorem fixed (q : Pack A) (d : Disks.Ground F K D I V i r) :
    stationary d.base.core (q.seedLaw d.base) (expect q.ν q.word) := by
  intro S mS
  have h := image_real d.base.core q.ν q.word (q.seedLaw d.base) mS
  rwa [pack_fixed q d.base] at h

theorem ratio_nn (C k : ℕ) : 0 ≤ ratio C k := by unfold ratio; positivity

theorem payment (n C : ℕ) (hk : 0 < k) : ratio C k*(k*n) = (C:ℝ)*n := by
  rw [ratio,←mul_assoc,div_mul_cancel₀ _ (by positivity)]

namespace Ready
variable (h : Ready d n k C a δ)
include h

theorem one : 1 ≤ C*(n:ℝ) := by exact_mod_cast Nat.mul_pos h.base h.long

theorem cost : (n:ℝ) ≤ C*(n:ℝ) :=
  le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast h.base)

theorem nonnegative : 0 ≤ δ := h.pos.trans h.below

theorem sparse (body : Batch d n k a (C*n) q.ν q.word) :
    Sparse d (q.seedLaw d.base) (a-2*ratio C k) (6*(C*n)+10*n) :=
  body.tape.sparse (fixed q d) h.long h.depth h.pos (h.below.trans h.small)
    h.toll_le (ratio_nn _ _) (payment n C h.depth).symm.le

theorem floor {μ : Measure K} [IsProbabilityMeasure μ]
    (sparse : Sparse d μ (a-2*ratio C k) (6*(C*n)+10*n)) :
    WindowFloor μ δ (5*ratio C k) (18*C*n) := by
  have le := (sub_le_self a (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) (ratio_nn C k))).trans h.below
  intro u N
  refine (sparse.lower (le.trans h.small) (by positivity) le h.rare u N).mono le_rfl ?_
  linarith only [mul_le_mul_of_nonneg_right h.approx (Nat.cast_nonneg (α := ℝ) N),
    h.cost,h.one]

theorem shifted (body : Batch d n k a (C*n) q.ν q.word)
    {Y : Type} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (P : Y → List A)
    (short : ∀ i, fee d (P i) ≤ C*n) :
    WindowFloor (image d.base.core ν P (q.seedLaw d.base)) δ (5*ratio C k) (18*C*n) := by
  refine h.floor (body.tape.shifted ν P (fixed q d) h.long h.depth h.pos
    (h.below.trans h.small) h.toll_le (ratio_nn _ _) (payment n C h.depth).symm.le ?_)
  exact fun i => ((show loss φ I (P i) ≤ fee d (P i) from le_add_of_nonneg_right (tax_nn d)).trans (short i)).trans
    (le_add_of_nonneg_right (tax_nn d))

theorem power (body : Batch d n k a (C*n) q.ν q.word)
    (ample : δ = 0 ∨ 6*ratio C k ≤ δ) (v : ℕ) (x : ℂ) :
    (q.seedLaw d.base).real {z : K | dist (z:ℂ) x ≤ period v} ≤ tolerance (δ/2*v-16*C*n) := by
  rcases ample with zero | room
  · refine ((measureReal_mono (μ := q.seedLaw d.base) (subset_univ _)).trans_eq probReal_univ).trans ?_
    apply Real.one_le_rpow (by norm_num)
    rw [zero]
    simp only [zero_div,zero_mul,zero_sub,neg_neg]
    positivity
  refine (Sparse.power (h.sparse body) v x).trans (tolerance_anti ?_)
  have margin : δ/2 ≤ a-2*ratio C k := by linarith only [h.approx,room]
  linarith only [mul_le_mul_of_nonneg_right margin (Nat.cast_nonneg (α := ℝ) v),h.cost]

end Ready
end Split

end CutOverlaps.History.Sets
