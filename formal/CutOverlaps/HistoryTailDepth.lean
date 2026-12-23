import CutOverlaps.HistoryTailPeel

/-! Uniformly in both the initial level and the window length, count
the available separated stages with every overhead retained. The error
is linear in the number of complete packets plus a fixed boundary cost. -/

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

variable {μ : Measure unitInterval} [IsProbabilityMeasure μ] {S : Set unitInterval}
    {u N : ℕ} {ξ : ℝ}

theorem packets (N : ℕ) (hk : 0 < k) (hn : 0 < n) (nn : 0 ≤ ξ)
    (fee : c ≤ ξ*(k*n)) :
    ∃ m : ℕ, 1 ≤ m ∧ N ≤ (m-1)*(k*n) ∧ m*c ≤ ξ*N+2*c := by
  let j := N/(k*n)
  have jle : j*(k*n) ≤ N := Nat.div_mul_le_self _ _
  have hi : N ≤ (j+1)*(k*n) := by
    have rem := Nat.mod_add_div N (k*n)
    have lt := Nat.mod_lt N (Nat.mul_pos hk hn)
    rw [mul_comm (k*n)] at rem
    rw [Nat.add_mul,Nat.one_mul]
    unfold j
    omega
  refine ⟨j+2,(show 1 ≤ 2 by decide).trans (Nat.le_add_left 2 j),hi,?_⟩
  have le : (j:ℝ)*(k*n) ≤ N := by exact_mod_cast jle
  rw [Nat.cast_add,Nat.cast_ofNat,add_mul]
  linarith only [mul_le_mul_of_nonneg_left fee (Nat.cast_nonneg (α := ℝ) j),
    mul_le_mul_of_nonneg_left le nn]

omit [Fintype σ] [Nonempty σ] in
theorem depth (hn : 0 < n) (m : ℕ) (hm : 1 ≤ m) (count : N ≤ (m-1)*(k*n))
    (fee : m*c ≤ ξ*N+2*c) (dc : 0 ≤ c) (nn : 0 ≤ ξ) (pos : 0 ≤ a)
    (small : a ≤ 1) (localFee : toll D ≤ n)
    (large : ξ*N+3*c+4*n ≤ (N:ℝ)) :
    ∃ l : ℕ, k+l ≤ m*k ∧ l*(n:ℝ)+n+c+2*toll D+m*c < N ∧
      (a-ξ)*N-3*c-5*n ≤ l*(a*n) := by
  let B := ξ*N+3*c+4*n
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have bn : 0 ≤ B := by unfold B; positivity
  let l := ⌊((N:ℝ)-B)/n⌋₊
  have low : (l:ℝ)*n ≤ N-B := (le_div_iff₀ pn).mp
    (Nat.floor_le (div_nonneg (sub_nonneg.mpr large) pn.le))
  have high : (N:ℝ)-B < (l+1:ℝ)*n := (div_lt_iff₀ pn).mp (Nat.lt_floor_add_one _)
  have lc : l*n ≤ N := by
    have le := low.trans (sub_le_self _ bn)
    exact_mod_cast le
  have le : l ≤ (m-1)*k := by
    rw [← mul_le_mul_iff_left₀ hn,Nat.mul_assoc]
    exact lc.trans count
  refine ⟨l,?_,?_,?_⟩
  · have eq : m*k = k + (m-1)*k := by
      conv_lhs => lhs; rw [show m = 1+(m-1) by omega]
      rw [add_mul,one_mul]
    rw [eq]
    exact Nat.add_le_add_left le _
  · unfold B at low
    linarith only [low,fee,pn,localFee]
  · have term := mul_le_mul_of_nonneg_left high.le pos
    have remove := mul_le_of_le_one_left (add_nonneg bn pn.le) small
    unfold B at term remove
    linarith only [term,remove]

theorem Tape.estimate (h : Tape D n (a*n) k c T) (fixed : stationary μ T)
    (mS : MeasurableSet S) (cov : Cover (G := G) S u (u+N) b) (big : 1 ≤ b)
    (hn : 0 < n) (hk : 0 < k) (pos : 0 ≤ a) (small : a ≤ 1)
    (localFee : toll D ≤ n) (nn : 0 ≤ ξ) (fee : c ≤ ξ*(k*n))
    (P : Piece G) (short : P.cost ≤ c+toll D) :
    μ.real (P.act ⁻¹' S) ≤ b * tolerance ((a-ξ)*N-3*c-5*n) := by
  obtain ⟨j,hj,count,price⟩ := packets N hk hn nn fee
  by_cases large : ξ*N+3*c+4*n ≤ (N:ℝ)
  · obtain ⟨l,pl,w,r⟩ := depth hn j hj count price h.extra nn pos small localFee large
    exact (h.many fixed mS cov hn hk pl w P short).trans
      (mul_le_mul_of_nonneg_left (tolerance_anti r) (zero_le_one.trans big))
  have le : (a-ξ)*N-3*c-5*n ≤ 0 := by
    linarith only [large,mul_le_of_le_one_left (Nat.cast_nonneg N) small,
      Nat.cast_nonneg (α := ℝ) n]
  have one : 1 ≤ tolerance ((a-ξ)*N-3*c-5*n) := by
    exact le_trans (by simp [tolerance]) (tolerance_anti le)
  exact ((measureReal_mono (μ := μ) (subset_univ _)).trans_eq probReal_univ).trans
    (one_le_mul_of_one_le_of_one_le big one)

end CutOverlaps.History.Tail
