import CutOverlaps.PacketGainReuseOriginal
import CutOverlaps.PacketGainBaseForward

/-! The two outer segments satisfy the marker edge test at a
fixed linear precision, uniformly in the common suffix. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
namespace DistinctPressure.PacketGain
open Cells Phase Components TestGeometry Pressure Pressure.Interval
open scoped Pointwise

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m k c a : ℕ} {B : Type}

variable {E : ℕ}

theorem edge_budget {M : ℕ} (pos : 0 < M) (room : c*n + M*m ≤ E*n) :
    period (E*n) ≤ period (c*n) / (M:ℝ)^m := by
  have cap : (M:ℝ) ≤ 2^M := by exact_mod_cast (Nat.lt_two_pow_self (n := M)).le
  have low : 0 < (M:ℝ) := Nat.cast_pos.mpr pos
  have bound : (M:ℝ)^m ≤ 2^(M*m) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ low.le cap _
  have eq (a : ℕ) : period a = 1/(2:ℝ)^a := by
    rw [period,tolerance_nat,one_div,one_div,inv_pow]
  rw [eq,eq,show (1:ℝ) / 2^(c*n) / (M:ℝ)^m = 1 / (2^(c*n)*(M:ℝ)^m) by field_simp]
  have enough : 2^(c*n) * (M:ℝ)^m ≤ 2^(E*n) := by
    refine (mul_le_mul_of_nonneg_left bound (by positivity : (0:ℝ) ≤ 2^(c*n))).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ (by norm_num) room
  exact one_div_le_one_div_of_le (by positivity) enough

theorem front_edge (G : Generators σ) (analytic : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (d : Piece G) {u v : Scale.Support G.family.system n}
    (room : c + G.family.system.letters.card ≤ E)
    (close : ∀ z : unitInterval,
      dist (((Piece.mk n u).join d).act z) (((Piece.mk n v).join d).act z) ≤ period (E*n)) :
    front G analytic d.value n c u = front G analytic d.value n c v := by
  letI := targetMetric G analytic d.value n
  have base := Nat.mul_le_mul_right n room
  rw [Nat.add_mul] at base
  exact Scale.close_label (((uniform_distance G analytic d.value u v
    (period_pos _).le).mpr close).trans (edge_budget G.family.system.nonempty.card_pos base))

theorem old_room {M B : ℕ} (room : c + M*B ≤ E) (length : m ≤ B*n) :
    c*n+M*m ≤ E*n := by
  have h := Nat.mul_le_mul_right n room
  rw [Nat.add_mul,Nat.mul_assoc] at h
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left M length) _).trans h

theorem old_edge {o : Source K} (r : Original G o) (d : Piece G) {u v : Word o.A m}
    (room : c*n + Fintype.card o.A*m ≤ E*n)
    (close : ∀ z : unitInterval,
      dist (((r.row u).join d).act z) (((r.row v).join d).act z) ≤ period (E*n)) :
    oldTag o d.value.val n c u = oldTag o d.value.val n c v := by
  have near : dist (oldMap o d.value.val u) (oldMap o d.value.val v) ≤ period (E*n) := by
    refine (ContinuousMap.dist_le (period_pos _).le).mpr fun z => ?_
    change dist (product o.f u ((d.act z):ℝ))
      (product o.f v ((d.act z):ℝ)) ≤ _
    rw [r.row_action u (d.act z),r.row_action v (d.act z)]
    exact close z
  exact Scale.close_label (near.trans (edge_budget Fintype.card_pos room))

end DistinctPressure.PacketGain
