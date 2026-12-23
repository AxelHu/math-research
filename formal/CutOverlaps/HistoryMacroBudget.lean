import CutOverlaps.HistoryMacroOne

/-! The number of complete packets is chosen without reference to the
separated alphabet. The factors 10 and 20 account for all three arrays. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.PacketGain Pressure Pressure.Interval
open scoped Classical
namespace CutOverlaps.History.Macro
open Cells Phase Tail Angles

variable {σ : Type*} [Fintype σ] [Nonempty σ] {K : Set unitInterval}
    {G : Generators σ} {n m M J k l c e u v N : ℕ} {a b d δ ε t : ℝ}
    {q : Source K} {D : Distortion.Data G.map Line.segment}

def depth (n N : ℕ) := 2*N/n + 1

theorem deep (hn : 0 < n) (N : ℕ) : 2*N ≤ depth n N*n :=
  ((Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self (2*N/n))).le

theorem exact_depth (hn : n ≤ N) : depth n N * n ≤ 3*N := by
  rw [depth,Nat.succ_mul]
  have h := Nat.div_mul_le_self (2*N) n
  omega

theorem width_bound (hN : n ≤ N) : width (depth n N)*n ≤ 10*N := by
  simp only [width,add_mul,one_mul]
  have := exact_depth hN
  omega

theorem length_budget (hn : 0 < n) (hN : n ≤ N) (M : ℕ) :
    M*width (depth n N) ≤ 10*M*N/n := by
  rw [Nat.le_div_iff_mul_le hn,Nat.mul_assoc M]
  exact (Nat.mul_le_mul_left M (width_bound hN)).trans_eq (by ring)

theorem price_budget (hN : n ≤ N) (hc : c ≤ n) (M : ℕ) :
    (M*width (depth n N):ℕ)*(n+c:ℝ) ≤ (20*M:ℕ)*(N:ℝ) := by
  have w : width (depth n N)*(n+c) ≤ 20*N := by
    rw [Nat.mul_add]
    have := Nat.mul_le_mul_left (width (depth n N)) hc
    have := width_bound hN
    omega
  have g : M*width (depth n N)*(n+c) ≤ 20*M*N :=
    (Nat.mul_assoc M _ _).le.trans ((Nat.mul_le_mul_left M w).trans_eq (by ring))
  exact_mod_cast g

theorem profile_budget (pos : 0 ≤ δ) (err : 0 ≤ ε) (hN : n ≤ N) (hc : c ≤ n)
    (rate : 12*c*δ ≤ ε*n) (start : 4*n*δ ≤ ε*N) (J : ℕ) :
    ((n+c+depth n N*(2*c):ℕ):ℝ)*(δ*J) ≤ ε*N*J := by
  have size : (depth n N:ℝ)*n ≤ 3*N := by exact_mod_cast exact_depth hN
  have pay := mul_le_mul_of_nonneg_left rate (Nat.cast_nonneg (α := ℝ) (depth n N))
  have large := mul_le_mul_of_nonneg_left size err
  have less := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) pos
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  push_cast
  linarith only [start,pay,large,less]

end CutOverlaps.History.Macro
