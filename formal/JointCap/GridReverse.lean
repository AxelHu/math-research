import JointCap.GridMoment

/-! The converse grid bound uses a separate geometric hypothesis.
All words in each cell must form a clique. -/

noncomputable section

open Real
open scoped Classical

namespace JointCap

variable {V Y B : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {a : Family V} {Q : V →L[ℝ] Y} {R n v q : ℝ}
  {k : a.I → B} {c : a.I → ℝ}

/-- Equal labels force adjacency, independently of how many labels a clique meets. -/
def GridClique (a : Family V) (Q : V →L[ℝ] Y) (R n : ℝ) (k : a.I → B) : Prop :=
  ∀ i j, k i = k j → Adj a Q R n i j

theorem grid_cell_cap (hc : Admissible a Q R n c) (hcell : GridClique a Q R n k)
    (b : B) : ∑ i with k i = b, c i ≤ 1 := by
  apply hc.bound
  intro i hi j hj
  exact hcell i j ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)

/-- Weighted arithmetic-geometric mean from two tangents to the exponential. -/
theorem grid_exp_chord (hq : 0 ≤ q) (hq' : q ≤ 1) (x : ℝ) :
    exp ((1 - q) * x) ≤ q + (1 - q) * exp x := by
  let y := (1 - q) * x
  have h₁ := mul_le_mul_of_nonneg_left (add_one_le_exp (-y)) (exp_pos y).le
  have h₂ := mul_le_mul_of_nonneg_left (add_one_le_exp (x - y)) (exp_pos y).le
  rw [← exp_add, add_neg_cancel, exp_zero] at h₁
  rw [← exp_add, add_sub_cancel] at h₂
  calc
    _ = q * (exp y * (-y + 1)) + (1 - q) * (exp y * (x - y + 1)) := by
      dsimp [y]
      ring
    _ ≤ _ := by
      simpa only [mul_one] using add_le_add (mul_le_mul_of_nonneg_left h₁ hq)
        (mul_le_mul_of_nonneg_left h₂ (sub_nonneg.mpr hq'))

/-- Multiplication by q - 1 makes the two Jensen directions agree. -/
theorem grid_signed_tangent (hq : 0 ≤ q) (x : ℝ) :
    (q - 1) * (q + (1 - q) * exp x) ≤ (q - 1) * exp ((1 - q) * x) := by
  rcases le_total q 1 with h | h
  · exact mul_le_mul_of_nonpos_left (grid_exp_chord hq h x) (sub_nonpos.mpr h)
  · apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h)
    have hx := mul_le_mul_of_nonpos_left (add_one_le_exp x) (sub_nonpos.mpr h)
    linarith only [hx, add_one_le_exp ((1 - q) * x)]

theorem grid_ratio_exp {p c h : ℝ} (hp : 0 < p) (hc : 0 < c) (hh : 0 < h) :
    p * exp (log h - log (p / c)) = h * c := by
  rw [exp_sub, exp_log hh, exp_log (div_pos hp hc), div_div_eq_mul_div,
    ← mul_div_assoc, mul_div_cancel_left₀ _ hp.ne']

theorem grid_log_tangent {p c h : ℝ} (hp : 0 < p) (hc : 0 < c) (hh : 0 < h) :
    p * log h + 1 * (p - h * c) ≤ p * log (p / c) := by
  have t := mul_le_mul_of_nonneg_left (add_one_le_exp (log h - log (p / c))) hp.le
  rw [grid_ratio_exp hp hc hh] at t
  linarith only [t]

theorem grid_power_tangent {p c h : ℝ} (hp : 0 < p) (hc : 0 < c) (hh : 0 < h)
    (hq : 0 ≤ q) :
    p * ((q - 1) * exp ((q - 1) * log h)) +
        (q - 1)^2 * exp ((q - 1) * log h) * (p - h * c) ≤
      (q - 1) * (p * exp ((q - 1) * log (p / c))) := by
  let x := log h - log (p / c)
  let y := (q - 1) * log h
  have hx : p * exp x = h * c := grid_ratio_exp hp hc hh
  have hy : y + (1 - q) * x = (q - 1) * log (p / c) := by
    dsimp [x, y]
    ring
  calc
    _ = p * exp y * ((q - 1) * (q + (1 - q) * exp x)) := by
      rw [← hx]
      dsimp [y]
      ring
    _ ≤ p * exp y * ((q - 1) * exp ((1 - q) * x)) :=
      mul_le_mul_of_nonneg_left (grid_signed_tangent hq x) (mul_pos hp (exp_pos y)).le
    _ = _ := by
      rw [← hy, exp_add]
      ring

/-- Summing the tangent correction costs at most the total charge of the cell. -/
theorem grid_cell_lower {b : B} (hh : 0 < gridMass a k b) (hcap : ∑ i with k i = b, c i ≤ 1)
    {L K : ℝ} {X : a.I → ℝ} (hK : 0 ≤ K)
    (h : ∀ i, a.p i * L + K * (a.p i - gridMass a k b * c i) ≤ X i) :
    gridMass a k b * L ≤ ∑ i with k i = b, X i := by
  calc
    _ ≤ ∑ i with k i = b, (a.p i * L + K * (a.p i - gridMass a k b * c i)) := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        Finset.sum_sub_distrib, ← Finset.mul_sum]
      apply le_add_of_nonneg_right
      apply mul_nonneg hK
      exact sub_nonneg.mpr (mul_le_of_le_one_right hh.le hcap)
    _ ≤ _ := Finset.sum_le_sum fun i _ => h i

theorem grid_mean_lower (hp : ∀ i, 0 < a.p i) (hc : Admissible a Q R n c)
    (hcell : GridClique a Q R n k) :
    -gridEntropy a k ≤ ∑ i, a.p i * log (a.p i / c i) := by
  rw [gridEntropy_eq, neg_neg, ← grid_partition a k Finset.univ (fun i =>
    a.p i * log (a.p i / c i))]
  apply Finset.sum_le_sum
  intro b hb
  have hh := gridMass_pos_of_mem hp hb
  exact grid_cell_lower hh (grid_cell_cap hc hcell b) zero_le_one
    (fun i => grid_log_tangent (hp i) (hc.pos i) hh)

theorem grid_signed_moment_lower (hp : ∀ i, 0 < a.p i) (hc : Admissible a Q R n c)
    (hcell : GridClique a Q R n k) (hq : 0 ≤ q) :
    (q - 1) * gridPower a k q ≤ (q - 1) * blockMoment a c q 0 := by
  simp only [gridPower, blockMoment, zero_mul, zero_add]
  rw [← grid_partition a k Finset.univ (fun i => a.p i * exp ((q - 1) * log (a.p i / c i))),
    Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b hb
  have hh := gridMass_pos_of_mem hp hb
  rw [← grid_mass_power hh q, mul_left_comm (q - 1), Finset.mul_sum]
  exact grid_cell_lower hh (grid_cell_cap hc hcell b)
    (mul_nonneg (sq_nonneg (q - 1)) (exp_pos ((q - 1) * log (gridMass a k b))).le)
    (fun i => grid_power_tangent (hp i) (hc.pos i) hh hq)

theorem grid_pressure_zero_lower (hp : ∀ i, 0 < a.p i) (htotal : ∑ i, a.p i = 1)
    (hc : Admissible a Q R n c) (hcell : GridClique a Q R n k) (hq : 0 ≤ q) :
    -gridRenyi a k q ≤ blockPressure a c q 0 := by
  by_cases h : q = 1
  · simp only [gridRenyi, blockPressure, if_pos h, zero_mul, zero_add]
    exact grid_mean_lower hp hc hcell
  · rw [gridRenyi, blockPressure, if_neg h, if_neg h, ← neg_sub q 1, div_neg, neg_neg]
    exact signed_log_div_le (gridPower_pos k hp htotal q) (blockMoment_pos hp htotal c q 0)
      (sub_ne_zero.mpr h) (grid_signed_moment_lower hp hc hcell hq)

theorem grid_pressure_lower (hp : ∀ i, 0 < a.p i) (htotal : ∑ i, a.p i = 1)
    (hc : Admissible a Q R n c) (hcell : GridClique a Q R n k)
    (htime : ∀ i, n ≤ a.duration i) (hv : 0 ≤ v) (hq : 0 ≤ q) :
    v * n - gridRenyi a k q ≤ blockPressure a c q v := by
  rw [sub_eq_add_neg]
  refine (add_le_add_right (grid_pressure_zero_lower hp htotal hc hcell hq) _).trans ?_
  apply blockPressure_shift hp htotal c q
  intro i
  rw [zero_mul, add_zero]
  exact mul_le_mul_of_nonneg_left (htime i) hv

/-- In particular every nonnegative pressure root obeys the upper grid bound. -/
theorem grid_root_upper (hp : ∀ i, 0 < a.p i) (htotal : ∑ i, a.p i = 1)
    (hc : Admissible a Q R n c) (hcell : GridClique a Q R n k)
    (htime : ∀ i, n ≤ a.duration i) (hn : 0 < n) (hv : 0 ≤ v) (hq : 0 ≤ q)
    (hroot : blockPressure a c q v ≤ 0) : v ≤ gridRenyi a k q / n := by
  have h := (grid_pressure_lower hp htotal hc hcell htime hv hq).trans hroot
  exact (le_div_iff₀ hn).mpr (sub_nonpos.mp h)

end JointCap
