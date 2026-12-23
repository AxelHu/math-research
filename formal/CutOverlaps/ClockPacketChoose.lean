import CutOverlaps.ClockPacketFixed

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts CutOverlaps
open Filter Cells Angles Dictionary TestGeometry
namespace DistinctPressure.PacketGain.Clock

open Components Phase
open scoped Classical

variable {A C a b d l n D m F t v V j r : ℕ} {β θ τ S σ₀ : ℝ}
variable {K : Set unitInterval} {q : Source K} {N U H L : ℕ} {ρ : ℝ}

theorem suffix_pick (U l : ℕ) (pu : 0 < U) (ul : U ≤ l) :
    ∃ t, 0 < t ∧ t ≤ l ∧ t*U ≤ l ∧ l ≤ 2*U*t := by
  have p : 0 < l/U := Nat.div_pos ul pu
  have lo := Nat.div_mul_le_self l U
  have hi := Nat.lt_mul_div_succ l pu
  refine ⟨l/U,p,Nat.div_le_self _ _,lo,?_⟩
  rw [Nat.mul_add,Nat.mul_one] at hi
  have add := Nat.le_mul_of_pos_right U p
  rw [Nat.mul_assoc,two_mul]
  omega

theorem layer_pick (C n l k : ℕ) (pl : 0 < l) (pk : 0 < k) (kn : k ≤ n) :
    ∃ d : ℕ, (C+1)*l*n ≤ d*k ∧ d*k ≤ (C+2)*l*n := by
  let a := (C+1)*l*n
  have le := Nat.div_mul_le_self a k
  have hi := Nat.lt_mul_div_succ a pk
  have add := kn.trans (Nat.le_mul_of_pos_left n pl)
  refine ⟨a/k+1,by rw [Nat.mul_comm _ k]; exact hi.le,?_⟩
  rw [Nat.succ_mul,Nat.succ_mul (C+1),Nat.add_mul]
  exact Nat.add_le_add le add

theorem reserve (pos : 0 < θ) (pt : 0 < τ) (size : 1 ≤ θ*n)
    (pl : 0 < l) (pn : 0 < n)
    (cheap : (N:ℝ) ≤ τ/4*U) (length : t*U ≤ l)
    (budget : (L:ℝ) ≤ θ*l) (clocks : (m:ℝ)*N ≤ θ*l)
    (scale : price q.ν id ≤ (N:ℝ)*n)
    (sig : 0 < β) (ub : β ≤ 1) (width : 1 ≤ b+a)
    (layers : ((C:ℝ)+2)*((a+2)*d+1) ≤ τ/4*(b+a))
    (small : unitFee A C d a b β*θ ≤ τ/2) :
    Reserve A C a b d m (L*n) t β θ τ ((l:ℝ)*n) (price q.ν id) := by
  have p : (1:ℝ) ≤ l := by exact_mod_cast pl
  have r := Nat.cast_nonneg (α := ℝ) n
  have h : t*U ≤ (l:ℝ) := by exact_mod_cast length
  refine ⟨one_le_mul_of_one_le_of_one_le p (by exact_mod_cast pn),pos,pt,?_,?_,?_,?_,
    sig,ub,width,layers,small⟩
  · rw [←mul_assoc]
    exact size.trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right pos.le p) r)
  · rw [Nat.cast_mul,←mul_assoc]
    exact mul_le_mul_of_nonneg_right budget r
  · apply (mul_le_mul_of_nonneg_left scale (Nat.cast_nonneg m)).trans
    rw [←mul_assoc,←mul_assoc]
    exact mul_le_mul_of_nonneg_right clocks r
  apply (mul_le_mul_of_nonneg_left scale (Nat.cast_nonneg t)).trans
  rw [←mul_assoc,←mul_assoc]
  apply mul_le_mul_of_nonneg_right _ r
  exact (mul_le_mul_of_nonneg_left cheap (Nat.cast_nonneg t)).trans
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h (by positivity))

end DistinctPressure.PacketGain.Clock
