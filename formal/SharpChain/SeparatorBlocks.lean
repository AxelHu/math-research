import SharpChain.PathForm

/-! Local lower bounds for runs between consecutive small entries.
The two end costs are split in half. A singleton leaves a positive
boundary term which pays for a neighboring doubleton. -/

noncomputable section
namespace SharpChain.Separation

def c (h : ℝ) := 1 + h^2
def g (h k : ℝ) := 89/100 - h*k

def step (h k x y : ℝ) : ℝ :=
  1/2 + (c h * x^2 - 2*x + (c k * y^2 - 2*y))/2 + 2*g h k*x*y

def singlePenalty (h x : ℝ) := ((x-1)^2 + (h*x)^2)/4
def doublePenalty (x : ℝ) := 11/400*(x-100/189)^2
def tax : ℝ := 3/2-200/189
def small : ℝ := 13/200

theorem c_lb (h : ℝ) : 1 ≤ c h := le_add_of_nonneg_right (sq_nonneg h)

theorem c_ub {h : ℝ} (hu : h^2 ≤ 7/50) : c h ≤ 57/50 := by
  unfold c
  linarith only [hu]

theorem g_lb {h k : ℝ} (hh : h^2 ≤ 7/50) (hk : k^2 ≤ 7/50) :
    3/4 ≤ g h k := by
  unfold g
  linarith only [hh,hk,sq_nonneg (h-k)]

theorem g_ub {h k : ℝ} (hh : 0 ≤ h) (hk : 0 ≤ k) : g h k ≤ 89/100 :=
  sub_le_self _ (mul_nonneg hh hk)

theorem step_comm (h k x y : ℝ) : step h k x y = step k h y x := by
  unfold step g
  ring

theorem step_unit {h k x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hxs : x ≤ small) (hys : y ≤ small) (hh : h^2 ≤ 7/50) (hk : k^2 ≤ 7/50) :
    tax + 1/1600 - 16/25*(x+y) < step h k x y := by
  have hg := mul_nonneg (mul_nonneg (show 0 ≤ g h k by linarith only [g_lb hh hk]) hx) hy
  unfold small at hxs hys
  unfold step tax
  linarith only [hg, hxs, hys, mul_nonneg (zero_le_one.trans (c_lb h)) (sq_nonneg x),
    mul_nonneg (zero_le_one.trans (c_lb k)) (sq_nonneg y)]

private theorem singleton_end {h k x z : ℝ} (hz : 0 ≤ z) (hs : z ≤ small)
    (hk : k^2 ≤ 7/50) :
    16/25*z + singlePenalty h x/2 ≤ step h k x z := by
  unfold small at hs
  have h1 := mul_le_mul_of_nonneg_right hk (sq_nonneg z)
  have h2 := mul_le_mul_of_nonneg_right hs hz
  unfold singlePenalty step g c
  linarith only [h1,h2,hz,sq_nonneg (3/8*(x-1)+89/100*z),
    sq_nonneg (3/8*(h*x)-k*z)]

theorem step_single {a h b z x t : ℝ}
    (hz : 0 ≤ z) (ht : 0 ≤ t) (hs : z ≤ small) (hs' : t ≤ small)
    (ha : a^2 ≤ 7/50) (hb : b^2 ≤ 7/50) :
    16/25*(z+t) + singlePenalty h x ≤ step a h z x + step h b x t := by
  rw [step_comm a h z x]
  linarith only [singleton_end (h := h) (x := x) hz hs ha,
    singleton_end (h := h) (x := x) ht hs' hb]

private theorem double_end {h k x z : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hs : z ≤ small) (hh : h^2 ≤ 7/50) (hk : k^2 ≤ 7/50) :
    -16/25*z + doublePenalty x ≤
      11/100*(x-100/189)^2 + (c k*z^2-2*z)/2 + 2*g h k*x*z := by
  have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (g_lb hh hk) hx) hz
  have h2 := mul_le_mul_of_nonneg_right (c_lb k) (sq_nonneg z)
  unfold small at hs
  have h3 := mul_le_mul_of_nonneg_right hs hz
  unfold doublePenalty
  linarith only [h1,h2,h3,hz,sq_nonneg (11/100*(x-100/189)+z)]

theorem step_double {a h k b z x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (ht : 0 ≤ t) (hs : z ≤ small) (hs' : t ≤ small)
    (ha : a^2 ≤ 7/50) (hh : h^2 ≤ 7/50) (hk : k^2 ≤ 7/50) (hb : b^2 ≤ 7/50) :
    tax - 16/25*(z+t) + (doublePenalty x + doublePenalty y) ≤
      step a h z x + step h k x y + step k b y t := by
  have h1 := double_end hx hz hs hh ha
  have h2 := double_end hy ht hs' hk hb
  rw [step_comm a h z x]
  unfold c g at h1 h2
  unfold tax step c g
  linarith only [h1,h2,sq_nonneg (h*x-k*y),sq_nonneg (x+y-200/189)]

end SharpChain.Separation
