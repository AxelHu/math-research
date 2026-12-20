import RealMultipliers.SlowPair

/-! Uniform logarithmic gain from the single transposition. The two
incoming points may be chosen independently on the invariant segment. -/

noncomputable section
namespace RealMultipliers.Example.Slow
open Letter

def input (r c : ℝ) (k : ℕ) (s : Bool) (x : ℝ) : ℝ :=
  r^k * ((if false = s then c else r*c) + r^2 * (r^k*x))

def weight (r b c : ℝ) : ℝ := b * (c*(1-r)/2)

variable {r b c x y : ℝ} {k : ℕ}

theorem log_gain (hb : 0 < b) (hb' : b ≤ 1) (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1) :
    b*(y-x) ≤ 2*(Real.log (1+b*y) - Real.log (1+b*x)) := by
  have hy' := hx.trans h
  have hx' : 0 < 1+b*x := by positivity
  have hy'' : 0 < 1+b*y := by positivity
  rw [← Real.log_div hy''.ne' hx'.ne']
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (Real.one_sub_inv_le_log_of_pos (div_pos hy'' hx')) (by norm_num : (0:ℝ) ≤ 2))
  rw [inv_div]
  nth_rw 1 [← div_self hy''.ne']
  rw [← sub_div, ← mul_div_assoc, le_div_iff₀ hy'']
  have hu : 1+b*y ≤ 2 := by linarith [mul_le_of_le_one_right hb.le hy]
  linarith [mul_le_mul_of_nonneg_left hu (mul_nonneg hb.le (sub_nonneg.mpr h))]

variable (A : Parameters r b c)
include A

theorem weight_pos : 0 < weight r b c :=
  mul_pos A.first (half_pos (mul_pos A.second (sub_pos.mpr A.small)))

theorem input_nonneg (k : ℕ) (s : Bool) (hx : 0 ≤ x) : 0 ≤ input r c k s x := by
  have hr := A.pos
  have hc := A.second
  unfold input
  split <;> positivity

theorem input_bound (k : ℕ) (hx : 0 ≤ x) (hx' : x ≤ 1) : input r c k false x ≤ 1 := by
  have hr := A.pos
  have hc := A.second
  have hq := pow_le_one₀ hr.le A.small.le (n := k)
  have hs : r^2 ≤ r := by nlinarith [A.small]
  unfold input
  rw [if_pos rfl]
  apply le_trans (mul_le_of_le_one_left (by positivity) hq)
  have ht := mul_le_of_le_one_right (pow_nonneg hr.le 2)
    ((mul_le_of_le_one_right (pow_nonneg hr.le k) hx').trans hq)
  linarith [A.right]

theorem input_gap (hk : r^k ≤ c*(1-r)/2) (hx : x ≤ 1) (hy : 0 ≤ y) :
    c*(1-r)/2 * r^k ≤ input r c k false y - input r c k true x := by
  have hr := A.pos
  have h1 := mul_le_of_le_one_right (pow_nonneg hr.le k) hx
  have h2 := mul_le_of_le_one_left (pow_nonneg hr.le k)
    (pow_le_one₀ hr.le A.small.le (n := 2))
  have h3 := (mul_le_mul_of_nonneg_left h1 (sq_nonneg r)).trans h2
  have h4 : 0 ≤ r^2 * (r^k*y) := by positivity
  simp only [input, ↓reduceIte, Bool.false_eq_true]
  rw [← mul_sub, mul_comm _ (r^k)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  linarith

theorem pair_score (k : ℕ) (s : Bool) (hx : 0 ≤ x) :
    score (maps r b c) x (expand (pair k s)) =
      Real.log (r^(2*k+4)) - 2 * Real.log (1+b*input r c k s x) := by
  have hr := A.pos
  have hb := A.first
  have hi := input_nonneg A k s hx
  have ht := (action_repeat r b c _ k).append
    ((action_center r b c _ false s).append (action_repeat r b c x k))
  have hall := (action_R r b c _).append ((action_F A hi).append ht)
  have hd : r * (r/(1+b*input r c k s x)^2 * (r^k * (r^2 * r^k))) =
      r^(2*k+4)/(1+b*input r c k s x)^2 := by
    rw [show 2*k+4 = k+k+4 by omega, pow_add, pow_add]
    ring
  rw [score, pair_expand, hall.derivative.deriv, hd, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_pow (1+b*input r c k s x)]
  norm_num

theorem pair_gain (hk : r^k ≤ c*(1-r)/2) :
    Gain r b c (expand (pair k true)) (expand (pair k false)) (weight r b c * r^k) := by
  rintro _ _ ⟨x,⟨hx,hx'⟩,rfl⟩ _ _ ⟨y,⟨hy,hy'⟩,rfl⟩
  have hg := input_gap A hk hx' hy
  have hl := mul_le_mul_of_nonneg_left hg A.first.le
  have hp : 0 ≤ c*(1-r)/2*r^k := by
    have hc := A.second
    have hr := A.pos
    have hs := sub_pos.mpr A.small
    positivity
  have he := log_gain A.first (by linarith [A.left, A.pos]) (input_nonneg A k true hx)
    (sub_nonneg.mp (hp.trans hg)) (input_bound A k hy hy')
  rw [pair_score A k true hx, pair_score A k false hy]
  unfold weight
  linarith

end RealMultipliers.Example.Slow
