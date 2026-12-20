import QuarterSlices.Angles
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The certificate checks a one-sided integer test for every difference
of two row numbers. The test applies on the entire open band. -/

noncomputable section
set_option maxHeartbeats 1400000
namespace QuarterSlices

def axes (a b t : ℝ) := |a-b*t| + |b+a*t|

def width (t : ℝ) :=
  (937500 * axes 117 44 t + 60 * axes 11753 10296 t + 15625) / 1220703125

theorem axes_change {u v : ℝ} (a : 0 ≤ u) (b : 0 ≤ v) (s t : ℝ) :
    axes u v t - axes u v s ≤ (u+v)*|t-s| := by
  have x := (le_abs_self _).trans (abs_abs_sub_abs_le (u-v*t) (u-v*s))
  have y := (le_abs_self _).trans (abs_abs_sub_abs_le (v+u*t) (v+u*s))
  rw [show u-v*t-(u-v*s) = -(v*(t-s)) by ring,abs_neg,abs_mul,abs_of_nonneg b] at x
  rw [show v+u*t-(v+u*s) = u*(t-s) by ring,abs_mul,abs_of_nonneg a] at y
  unfold axes
  linarith only [x,y]

theorem width_change {s t : ℝ} (n : t ≠ s) :
    width t - width s < |t-s| := by
  have x := axes_change (u:=117) (v:=44) (by norm_num) (by norm_num) s t
  have y := axes_change (u:=11753) (v:=10296) (by norm_num) (by norm_num) s t
  have p := abs_pos.mpr (sub_ne_zero.mpr n)
  unfold width
  linarith only [p,x,y]

theorem mass_val {a : Point} (ha : a.valid) (u v : ℤ) :
    (a.mass u v : ℝ) = axes u v a.val * a.den := by
  have d := (Point.bounds ha).1
  have e (x : ℝ) : |x| * a.den = |x * a.den| := by rw [abs_mul,abs_of_pos d]
  rw [Point.mass,axes,add_mul,e,e]
  simp only [Point.val,sub_mul,add_mul,mul_assoc,div_mul_cancel₀ _ d.ne']
  simp

theorem pad_val {a : Point} (ha : a.valid) :
    (a.pad : ℝ) = width a.val * (scale:ℝ) * a.den := by
  rw [Point.pad, Int.cast_add, Int.cast_add, Int.cast_mul, Int.cast_mul,
    mass_val ha, mass_val ha]
  norm_num [scale,width]
  ring

theorem forward_sound {a b : Point} {p q : ℤ} (ha : a.valid) (hb : b.valid)
    (l : q*a.val < (p:ℝ)) (r : (p:ℝ) < q*b.val + width b.val) :
    forward a b q = true := by
  have da := (Point.bounds ha).1
  have db := (Point.bounds hb).1
  rw [Point.val,← mul_div_assoc,div_lt_iff₀ da] at l
  have u : q*a.num/a.den < p := (Int.ediv_lt_iff_lt_mul
    (show 0 < a.den by exact_mod_cast da)).mpr (by exact_mod_cast l)
  have v : ((q*a.num/a.den : ℤ) : ℝ) + 1 ≤ p := by exact_mod_cast (Int.add_one_le_of_lt u)
  have h : ((q*a.num/a.den : ℤ) + 1 : ℤ) * scale * b.den <
      q*b.num*scale + b.pad := by
    have t := mul_lt_mul_of_pos_right (v.trans_lt r) db
    have m : ((q*a.num/a.den : ℤ) : ℝ) * (scale:ℝ) * b.den + (scale:ℝ) * b.den <
        q*(b.num:ℝ)*scale + b.pad := by
      rw [pad_val hb]
      rw [Point.val, show ((q:ℝ)*(b.num / (b.den:ℝ)) + width ((b.num:ℝ)/b.den))*b.den =
          (q:ℝ)*b.num + width ((b.num:ℝ)/b.den)*b.den by
            rw [add_mul,mul_assoc,div_mul_cancel₀ _ db.ne']] at t
      unfold Point.val scale
      norm_num
      linarith only [t]
    have n : (q*a.num/a.den : ℤ) * scale * b.den + scale * b.den <
        q*b.num*scale + b.pad := by exact_mod_cast m
    simpa only [add_mul,one_mul] using n
  exact decide_eq_true h

theorem possible_sound {a b : Point} {p q : ℤ} {t : ℝ} (ha : a.valid) (hb : b.valid)
    (l : a.val < t) (r : t < b.val)
    (s : q*t ≤ (p:ℝ)) (h : (p:ℝ) ≤ q*t + width t) :
    possible a b q = true := by
  rcases lt_trichotomy q 0 with n|n|n
  · have q0 : (q:ℝ) < 0 := by exact_mod_cast n
    have q1 : (q:ℝ) ≤ -1 := by exact_mod_cast (show q ≤ -1 by omega)
    have w := width_change l.ne'
    rw [abs_of_pos (sub_pos.mpr l)] at w
    rw [possible,if_neg n.ne,if_neg (not_lt.mpr n.le)]
    exact forward_sound hb ha ((mul_lt_mul_of_neg_left r q0).trans_le s)
      (h.trans_lt (by nlinarith only [w,mul_le_mul_of_nonneg_right q1 (sub_nonneg.mpr l.le)]))
  · simp [possible,n]
  have q0 : (0:ℝ) < q := by exact_mod_cast n
  have q1 : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have w := width_change r.ne
  rw [abs_of_neg (sub_neg.mpr r)] at w
  rw [possible,if_neg n.ne',if_pos n]
  exact forward_sound ha hb ((mul_lt_mul_of_pos_left l q0).trans_le s)
    (h.trans_lt (by nlinarith only [w,mul_le_mul_of_nonneg_right q1 (sub_nonneg.mpr r.le)]))

theorem every_spec {p : ℕ → Bool} {n : ℕ} (h : every p n) :
    ∀ j < n, p j = true := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    rw [every,Bool.and_eq_true] at h
    intro j hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · exact h.1
    exact ih h.2 j lt

theorem tally_card (a b : Point) (j n : ℕ) :
    ((Finset.range n).filter fun i : ℕ => possible a b ((i:ℤ)-j)).card = tally a b j n := by
  rw [Finset.card_filter]
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [Finset.sum_range_succ,ih,tally]

theorem bounded_rows {a b : Point} {m j : ℕ} {t : ℝ} {R : Finset ℕ}
    (ha : a.valid) (hb : b.valid) (ok : rowCheck a b m)
    (l : a.val < t) (r : t < b.val) (hj : j < 13)
    (bound : ∀ i ∈ R, i < 13)
    (gap : ∀ i ∈ R, ∃ p : ℤ, ((i:ℤ)-j:ℤ)*t ≤ (p:ℝ) ∧
      (p:ℝ) ≤ ((i:ℤ)-j:ℤ)*t + width t) : R.card ≤ m := by
  have k : tally a b j 13 ≤ m := of_decide_eq_true (every_spec ok j hj)
  rw [← tally_card] at k
  apply le_trans _ k
  refine Finset.card_le_card fun i hi => Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (bound i hi),?_⟩
  obtain ⟨p,x,y⟩ := gap i hi
  exact possible_sound ha hb l r x y

end QuarterSlices
