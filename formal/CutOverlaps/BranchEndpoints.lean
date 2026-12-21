import CutOverlaps.InverseBranch
import CutOverlaps.ReturnScale

/-! Both endpoints of the exact inverse-branch return problem.
The return is tested on the two suffixes, beginning at the
currently ambiguous target. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Components

variable {A X Y : Type*} [MetricSpace X] [MetricSpace Y] {f : A → Action X}

def returns (g : Extension f Y) (B t : ℝ) (n s : ℕ) (x y : Path A) (L : ℕ) : Prop :=
  let d := spanLength n s L
  Branch g d x y (tolerance (2 * B^d * t^3))

variable [CompactSpace X] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] {g : Extension f Y} {x y : Path A} {B : ℝ} {c n s i l K D : ℕ}

theorem not_first (base : 1 ≤ B) (hc : 0 < c) (hm : Fintype.card A ≤ n)
    (bad : y ∉ ((Q f c n).reading (i+1)).atPoint x) :
    ¬ returns g B (scale c n i) n s x y 1 := by
  intro h
  unfold returns at h
  simp only [spanLength,Nat.sub_self,zero_mul,add_zero] at h
  have large : 1 ≤ scale c n i := one_le_pow₀ (by norm_num)
  have e : 2 * scale c n i ^ 2 ≤ 2 * B^n * scale c n i ^ 3 := by
    have u : 2 ≤ 2 * B^n := le_mul_of_one_le_right (by norm_num) (one_le_pow₀ base)
    exact mul_le_mul u (pow_le_pow_right₀ large (by decide)) (sq_nonneg _)
      ((by norm_num : (0:ℝ) ≤ 2).trans u)
  have v := apart_finer hc hm bad
  rw [dist_comm] at v
  exact v.not_ge ((h.near (tolerance_pos _).le).trans (tolerance_anti e))

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A] in
theorem Room.from_cost (room : Room g D) {m d : ℕ} {target cost : ℝ}
    (nn : 0 ≤ target) (budget : ((D*(m+d):ℕ):ℝ) + target ≤ cost)
    (low : dist (multiply f d x) (multiply f d y) ≤ tolerance (cost - (D*m:ℕ))) :
    Branch g d x y (tolerance target) := by
  rw [Nat.mul_add,Nat.cast_add] at budget
  apply room.branch
  · exact low.trans (tolerance_anti (by linarith only [budget,nn]))
  · refine (mul_le_mul_of_nonneg_left low (by positivity)).trans ?_
    rw [tolerance_cost]
    exact tolerance_anti (by linarith only [budget])

theorem Room.finish (room : Room g D) (base : 1 ≤ B) (hc : 0 < c) (hk : K+1 ≤ c)
    (covers : Covers B K c) (big : 8 ≤ n) (hd : D ≤ n) (hl : l < 2^i)
    (h : y ∈ (context f c n ((K+1)*n) i l).atPoint x) :
    returns g B (scale c n i) n ((K+1)*n)
      (shift ((l:ℤ)*((K+1)*n:ℕ)) x) (shift ((l:ℤ)*((K+1)*n:ℕ)) y) (2^i-l) := by
  let s := (K+1)*n
  let d := spanLength n s (2^i-l)
  have lo := width_long hc n i
  have hs : n ≤ s := Nat.le_mul_of_pos_left _ (Nat.succ_pos K)
  have len : spanLength n s (2^i) ≤ width c n i :=
    schedule_length hs (Nat.mul_le_mul_right n hk) i
  have eq : l*s + d = spanLength n s (2^i) := remaining hl
  have fine : B^d ≤ scale c n i ^ (1/4:ℝ) :=
    covers.power base (by rw [←eq]; exact Nat.le_add_left _ _)
  have budget := power_budget (hd.trans lo) (eq.le.trans len) (big.trans lo) fine
  have bound := suffix_close room.internal hs hl h
  have p : 0 < B := zero_lt_one.trans_le base
  refine room.from_cost (m := l*s) (cost := scale c n i ^ (7/2:ℝ)) ?_ budget ?_
  · unfold scale magnitude
    positivity
  · unfold part at bound
    rw [Nat.cast_mul l s,dist_comm] at bound
    exact bound

end CutOverlaps.Components
