import ChainOptima.Obstruction.Coordinates

/-! A four-dimensional family with a universal optimizer. Its
three-dimensional section with b = 0 separates a finite union
of optimal positive cores from a uniform multiplicative margin. -/

noncomputable section
namespace ChainOptima.Obstruction.Four

open Node

def probe (a b c : ℝ) (n : ℕ) := c - 2*b*r n + a*r n^2

/-- The zero mass at spine 0 allows leaf 0 to represent the
universal terminal point on the same underlying order. -/
def w (a b c d : ℝ) : Node → ℝ
  | root => a
  | spine 0 => 0
  | spine (n+1) => d*r n
  | leaf 0 => d+c
  | leaf (n+1) => d*(r n-r n^2)+2*b*r n
  | test 0 => b/8
  | test (n+1) =>
    r (n+1)/8 * (if n % 2 = 0 then probe d b c (n/2) else probe a d c (n/2))

def Good (a b c d : ℝ) : Prop := ∀ x, 0 ≤ w a b c d x

variable {a b c d : ℝ}

theorem Good.a0 (h : Good a b c d) : 0 ≤ a := h root

theorem Good.b0 (h : Good a b c d) : 0 ≤ b := by
  have hp : 0 ≤ b/8 := h (test 0)
  linarith only [hp]

theorem Good.d0 (h : Good a b c d) : 0 ≤ d :=
  nonneg_of_mul_nonneg_left (show 0 ≤ d*r 0 from h (spine 1)) (r_pos 0)

theorem Good.first (h : Good a b c d) (i : ℕ) : 0 ≤ probe d b c i := by
  have he := h (test (2*i+1))
  rw [w,if_pos (show 2*i % 2 = 0 by omega),show 2*i/2=i by omega] at he
  exact nonneg_of_mul_nonneg_right he (div_pos (r_pos _) (by norm_num))

theorem Good.second (h : Good a b c d) (i : ℕ) : 0 ≤ probe a d c i := by
  have he := h (test (2*i+1+1))
  rw [w,if_neg (show ¬ (2*i+1) % 2 = 0 by omega),show (2*i+1)/2=i by omega] at he
  exact nonneg_of_mul_nonneg_right he (div_pos (r_pos _) (by norm_num))

theorem Good.c0 (h : Good a b c d) : 0 ≤ c := by
  by_contra! hc
  obtain ⟨i,hi⟩ := r_small h.a0 (neg_pos.mpr hc)
  have hh := mul_le_mul_of_nonneg_left (r_lt i).le (mul_nonneg h.a0 (r_pos i).le)
  have hu := h.second i
  unfold probe at hu
  linarith only [hi,hh,hu,mul_nonneg h.d0 (r_pos i).le]

theorem Good.b_bound (h : Good a b c d) : b ≤ c+d/4 := by
  have hp := h.first 0
  rw [probe,show r 0 = 1/2 by norm_num [r]] at hp
  linarith only [hp]

theorem Good.degenerate (h : Good a b c d) (hz : c = 0) : d = 0 ∧ b = 0 := by
  have hd : d = 0 := (Legal.of_tests h.a0 h.d0 h.c0 h.second).spine_zero hz
  exact ⟨hd,by linarith only [h.b0,h.b_bound,hz,hd]⟩

theorem Good.of_probes (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (h₁ : ∀ n, 0 ≤ probe d b c n) (h₂ : ∀ n, 0 ≤ probe a d c n) :
    Good a b c d := by
  intro x
  cases x with
  | root => exact ha
  | spine n =>
    cases n with
    | zero => exact le_rfl
    | succ n => exact mul_nonneg hd (r_pos n).le
  | leaf n =>
    cases n with
    | zero => exact add_nonneg hd hc
    | succ n =>
      have hu : r n^2 ≤ r n := by
        rw [pow_two]
        exact mul_le_of_le_one_right (r_pos n).le (r_lt n).le
      exact add_nonneg (mul_nonneg hd (sub_nonneg.mpr hu))
        (mul_nonneg (mul_nonneg (by norm_num) hb) (r_pos n).le)
  | test n =>
    cases n with
    | zero => exact div_nonneg hb (by norm_num)
    | succ n =>
      rw [w]
      apply mul_nonneg (div_nonneg (r_pos _).le (by norm_num))
      split
      · exact h₁ _
      · exact h₂ _

theorem Good.curve (hd : 0 ≤ d) (hb : 0 ≤ b) (hu : ∀ i, 0 ≤ probe d b (d^2) i) :
    Good 1 b (d^2) d := by
  apply Good.of_probes zero_le_one hb (sq_nonneg _) hd hu
  intro i
  unfold probe
  linarith only [sq_nonneg (d-r i)]

theorem side_good (hd : 0 ≤ d) : Good 1 0 (d^2) d := by
  apply Good.curve hd le_rfl
  intro i
  unfold probe
  linarith only [sq_nonneg d,mul_nonneg hd (sq_nonneg (r i))]

def scale (n : ℕ) := r n ^ 2

theorem scale_pos (n : ℕ) : 0 < scale n := pow_pos (r_pos n) 2

theorem tie_good (n : ℕ) :
    Good 1 (scale n * r n) (scale n ^ 2) (scale n) := by
  apply Good.curve (scale_pos n).le (mul_pos (scale_pos n) (r_pos n)).le
  intro i
  have hp := mul_nonneg (scale_pos n).le (sq_nonneg (r i - r n))
  unfold probe scale at *
  linarith only [hp]

end ChainOptima.Obstruction.Four
