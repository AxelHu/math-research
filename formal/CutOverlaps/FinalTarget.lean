import CutOverlaps.CommonProduct
import CutOverlaps.InverseBound

/-! The last target cannot have a rival. This includes k = 1.
A common product is cancelled only once, regardless of the number
of previous targets with equal products but different spellings. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Components

theorem remaining {n s k l : ℕ} (hl : l < k) :
    l*s + spanLength n s (k-l) = spanLength n s k := by
  rw [spanLength,spanLength,show k-1 = l+(k-l-1) by omega,add_mul]
  omega

theorem enough {t : ℝ} (ht : 4 ≤ t) : 4*t^2 ≤ t ^ (7/2:ℝ) := by
  have p : 1 ≤ t := by linarith
  calc
    _ ≤ t*t^2 := mul_le_mul_of_nonneg_right ht (sq_nonneg _)
    _ = t ^ ((3:ℕ):ℝ) := by rw [Real.rpow_natCast]; ring
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le p (by norm_num)

variable {A M : Type*} [Monoid M] [MetricSpace M] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] {f : A → M}
    {c D n s i l : ℕ} {x y : Path A}

def context (f : A → M) (c n s i l : ℕ) :=
  ((Q f c n).history i s (2^i) (productLabel f n) l).pair (Z f c n s i)

theorem suffix_close (lower : InverseBound f D) (hs : n ≤ s) (hl : l < 2^i)
    (h : x ∈ (context f c n s i l).atPoint y) :
    dist (part f (l*s) (spanLength n s (2^i-l)) x)
      (part f (l*s) (spanLength n s (2^i-l)) y) ≤
      tolerance (scale c n i ^ (7/2:ℝ) - (D*(l*s):ℕ)) := by
  have same := common_product (f := f) (i := i) (q := Q f c n) hs hl h.1
  have step := lower.remove same (spanLength n s (2^i-l))
  rw [remaining hl] at step
  rw [←tolerance_cost]
  exact step.trans (mul_le_mul_of_nonneg_left (close_Z h.2) (by positivity))

theorem last_known (lower : InverseBound f D) (hc : 0 < c) (hs : n ≤ s) (hs' : s ≤ c*n)
    (hm : Fintype.card A ≤ n) (big : 2 ≤ n) (hd : D ≤ n) (last : l+1 = 2^i)
    (h : x ∈ (context f c n s i l).atPoint y) :
    x ∈ ((Q f c n).observe (i+1) ((l:ℤ)*s)).atPoint y := by
  have hl : l < 2^i := by omega
  have b := suffix_close lower hs hl h
  rw [show 2^i-l = 1 by omega,show spanLength n s 1 = n by simp [spanLength]] at b
  have lo := width_long hc n i
  have left : l*s ≤ width c n i := by
    refine le_trans ?_ (schedule_length hs hs' i)
    rw [spanLength,←last]
    exact Nat.le_add_left _ _
  have charge := count_cost (hd.trans lo) left
  have a : 4 ≤ scale c n i := by
    have z : (2:ℝ) ≤ width c n i := by exact_mod_cast big.trans lo
    unfold scale
    linarith only [z,twice (width c n i)]
  have e := enough a
  have sd : tolerance (scale c n i ^ (7/2:ℝ) - (D*(l*s):ℕ)) ≤
      tolerance (2 * scale c n i ^ 2) := by
    apply tolerance_anti
    change ((D*(l*s):ℕ):ℝ) ≤ scale c n i ^ 2 at charge
    linarith only [charge,e,sq_nonneg (scale c n i)]
  by_contra bad
  have z : shift (l*s:ℕ) x ∉ ((Q f c n).reading (i+1)).atPoint (shift (l*s:ℕ) y) := by
    rw [Nat.cast_mul]
    exact bad
  exact (apart_finer hc hm z).not_ge (b.trans sd)

end CutOverlaps.Components
