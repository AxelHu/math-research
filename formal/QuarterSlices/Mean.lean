import QuarterSlices.Check
import QuarterSlices.Angles

/-! The angular integral of the logarithmic bound, evaluated as a finite sum. -/

noncomputable section
set_option maxHeartbeats 1200000

namespace QuarterSlices

def Table.energy : Table → Point → Point → ℝ
  | .leaf m _ _, a, b => angle a b * Real.log m
  | .fork c l r, a, b => l.energy a c + r.energy c b

theorem check_leaf {m : ℕ} {a b : Point} {u v : ℤ}
    (h : (Table.leaf m u v).ok a b) :
    a.valid ∧ b.valid ∧ angleCheck a b u v ∧ priceCheck m ∧ rowCheck a b m := by
  simpa only [Table.ok, Bool.and_eq_true, and_assoc] using h

theorem check_fork {a b c : Point} {l r : Table} (h : (Table.fork c l r).ok a b) :
    l.ok a c ∧ r.ok c b := by
  simpa only [Table.ok, Bool.and_eq_true] using h

theorem Table.sound {t : Table} {a b : Point} (h : t.ok a b) :
    a.val < b.val ∧ 0 < t.low ∧
    (t.low : ℝ) ≤ 10000000000 * angle a b ∧
    10000000000000000000 * t.energy a b ≤ (t.high:ℝ) * Real.log 125 := by
  induction t generalizing a b with
  | leaf m u v =>
    obtain ⟨ha,hb,ang,pr,_⟩ := check_leaf h
    obtain ⟨ord,upos,d,e⟩ := angle_sound ha hb ang
    obtain ⟨_,_,pp⟩ := price_sound pr
    have lg : 0 ≤ Real.log 125 := Real.log_nonneg (by norm_num)
    have ap : 0 ≤ angle a b := sub_nonneg.mpr (Real.arctan_strictMono.monotone ord.le)
    refine ⟨ord,upos,d,?_⟩
    rw [Table.energy,Table.high,Int.cast_mul,Int.cast_natCast]
    calc
      _ = (10000000000 * angle a b) * (1000000000 * Real.log m) := by ring
      _ ≤ (10000000000 * angle a b) * ((price m).units * Real.log 125) :=
        mul_le_mul_of_nonneg_left pp (by positivity)
      _ ≤ v * ((price m).units * Real.log 125) := mul_le_mul_of_nonneg_right e (by positivity)
      _ = _ := by ring
  | fork c l r ih jh =>
    obtain ⟨p,q⟩ := check_fork h
    obtain ⟨u,e,f,g⟩ := ih p
    obtain ⟨w,j,k,n⟩ := jh q
    rw [Table.low,Table.energy,Table.high,Int.cast_add,Int.cast_add]
    refine ⟨u.trans w,add_pos e j,?_,?_⟩
    · unfold angle at *
      linarith only [f,k]
    · linarith only [g,n]

def exponent : ℝ := 3923980509433698789 / 15707963042000000000

theorem threshold : 0 < exponent ∧ exponent < 249809/1000000 ∧
    (249809/1000000:ℝ) < 1/4 := by norm_num [exponent]

theorem chart_period : angle left right = Real.pi / 2 := by
  norm_num [angle, Point.val, left, right, Real.arctan_neg, Real.arctan_one]
  ring

theorem angular_mean :
    chart.energy left right ≤ exponent * (Real.pi / 2) * Real.log 125 := by
  obtain ⟨_,_,lo,hi⟩ := Table.sound accepted
  rw [sizes.2.1, chart_period] at lo
  rw [sizes.2.2] at hi
  norm_num at lo hi
  have l : 0 ≤ Real.log 125 := Real.log_nonneg (by norm_num)
  unfold exponent
  nlinarith only [hi, mul_le_mul_of_nonneg_right lo l]

end QuarterSlices
