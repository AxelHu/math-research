import SharpChain.EdgeBasic

noncomputable section

namespace SharpChain

namespace Path

/-- The linear term is a common test slope. We maximize twice this slope times
the mass minus the quadratic form, with no constraint on the mass. -/
def reward (p a x : ℝ) : ℝ := 2 * p * x - (1 + a^2) * x^2

def coupling (a b : ℝ) : ℝ := 89/100 - a * b

def link (a b x y : ℝ) : ℝ := 2 * coupling a b * x * y

def two (p a b x y : ℝ) : ℝ :=
  reward p a x - link a b x y + reward p b y

def three (p a b c x y z : ℝ) : ℝ :=
  two p a b x y - link b c y z + reward p c z

/-- The coefficient on the last point includes the possible interaction with
the first point beyond these four. -/
def four (p a b c d e x y z w : ℝ) : ℝ :=
  three p a b c x y z - link c d z w + reward p d w - e * w

variable {p a b c d e x y z w : ℝ}

theorem coupling_lower (ha : a^2 ≤ 7/50) (hb : b^2 ≤ 7/50) :
    3/4 ≤ coupling a b := by
  unfold coupling
  linarith only [ha, hb, sq_nonneg (a-b)]

theorem link_pos (ha : a^2 ≤ 7/50) (hb : b^2 ≤ 7/50) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    0 ≤ link a b x y :=
  mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith [coupling_lower ha hb])) hx) hy

@[simp] theorem reward_zero (p a : ℝ) : reward p a 0 = 0 := by simp [reward]

@[simp] theorem link_zero_left (a b y : ℝ) : link a b 0 y = 0 := by simp [link]

@[simp] theorem link_zero_right (a b x : ℝ) : link a b x 0 = 0 := by simp [link]

theorem single_bound (p a x : ℝ) : reward p a x ≤ p^2 := by
  unfold reward
  linarith only [sq_nonneg (p-x), sq_nonneg (a*x)]

theorem pair_bound (p a b x y : ℝ) : two p a b x y ≤ 200/189 * p^2 := by
  unfold two reward link coupling
  linarith only [sq_nonneg (x+y-200/189*p), sq_nonneg (x-y), sq_nonneg (a*x-b*y)]

theorem triple_bound (p : ℝ) (ha : a^2 ≤ 7/50) (hb : b^2 ≤ 7/50) (hc : c^2 ≤ 7/50)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    three p a b c x y z ≤ 2 * p^2 := by
  have h₁ : 0 ≤ 2 * coupling a b - (1 + a^2) := by linarith [coupling_lower ha hb]
  have h₂ : 0 ≤ 2 * coupling b c - (1 + c^2) := by linarith [coupling_lower hb hc]
  have h₃ : 0 ≤ 1 + b^2 - ((1 + a^2) + (1 + c^2)) / 4 := by linarith [sq_nonneg b]
  calc
    _ ≤ reward p a (x+y/2) + reward p c (z+y/2) := by
      unfold three two link reward
      linarith only [mul_nonneg h₁ (mul_nonneg hx hy), mul_nonneg h₂ (mul_nonneg hy hz),
        mul_nonneg h₃ (sq_nonneg y)]
    _ ≤ _ := by linarith only [single_bound p a (x+y/2), single_bound p c (z+y/2)]

def curvature (a b c d : ℝ) : ℝ :=
  4 * coupling a b + 8 * coupling b c + 4 * coupling c d -
    ((1+a^2) + 4*(1+b^2) + 4*(1+c^2) + (1+d^2))

theorem curvature_pos (ha : a^2 ≤ 7/50) (hb : b^2 ≤ 7/50)
    (hc : c^2 ≤ 7/50) (hd : d^2 ≤ 7/50) :
    0 ≤ curvature a b c d := by
  unfold curvature
  linarith [coupling_lower ha hb, coupling_lower hb hc, coupling_lower hc hd]

/-- Quadratic expansion along (1,-2,2,-1), including the outer interaction. -/
theorem variation (p a b c d e x y z w : ℝ) :
    ∃ slope : ℝ, ∀ t : ℝ,
      four p a b c d e (x+t) (y-2*t) (z+2*t) (w-t) =
        four p a b c d e x y z w + t*slope + t^2*curvature a b c d := by
  refine ⟨-2*(1+a^2)*x + 4*(1+b^2)*y - 4*(1+c^2)*z + 2*(1+d^2)*w -
    2*coupling a b*(y-2*x) - 4*coupling b c*(y-z) - 2*coupling c d*(2*w-z) + e, ?_⟩
  intro t
  unfold four three two link reward curvature
  ring

end Path

end SharpChain
