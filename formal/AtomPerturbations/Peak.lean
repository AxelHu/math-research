import AtomPerturbations.Tail

/-! Polynomial tests for the multiplicity of a single tail value.
Raising a quadratic peak to the nth power needs only finitely many
moments, all of order at least k. -/

noncomputable section
namespace AtomPerturbations.Tail

open Filter Topology

/-- A quadratic with value one at t and smaller values elsewhere. -/
def peak (c t u : ℝ) : ℝ := 1 - c * (u - t) ^ 2

/-- Validity on a particular tail. -/
def Admits (x : Tail) (c t : ℝ) : Prop := ∀ i, 0 ≤ peak c t (x.size i)

theorem peak_le_one {c : ℝ} (hc : 0 < c) (t u : ℝ) : peak c t u ≤ 1 :=
  sub_le_self _ (mul_nonneg hc.le (sq_nonneg _))

theorem peak_lt_one {c t u : ℝ} (hc : 0 < c) (h : u ≠ t) : peak c t u < 1 :=
  sub_lt_self _ (mul_pos hc (sq_pos_of_ne_zero (sub_ne_zero.mpr h)))

theorem admits_of_bound {x : Tail} {M t : ℝ} (ht : 0 < t) (hb : x.mass ≤ M) :
    x.Admits ((M + t) ^ 2)⁻¹ t := by
  have hM := x.mass_nonneg.trans hb
  intro i
  have hi := (x.size_le_mass i).trans hb
  have hp := x.pos i
  have hsq : (x.size i - t)^2 ≤ (M+t)^2 := by
    nlinarith [mul_nonneg (show 0 ≤ M + x.size i by linarith)
      (show 0 ≤ M + 2*t - x.size i by linarith)]
  unfold peak
  rw [sub_nonneg, inv_mul_le_iff₀ (show 0 < (M+t)^2 by positivity), mul_one]
  exact hsq

theorem common_peak (x y : Tail) {t : ℝ} (ht : 0 < t) :
    ∃ c, 0 < c ∧ x.Admits c t ∧ y.Admits c t := by
  have ha := x.mass_nonneg
  have hb := y.mass_nonneg
  exact ⟨((x.mass + y.mass + t) ^ 2)⁻¹, by positivity,
    admits_of_bound ht (le_add_of_nonneg_right hb),
    admits_of_bound ht (le_add_of_nonneg_left ha)⟩

/-- Polynomial test of degree k + 2n and vanishing order at least k. -/
def test (x : Tail) (c t : ℝ) (k n : ℕ) : ℝ :=
  ∑' i, x.size i ^ k * peak c t (x.size i) ^ n

variable {x y : Tail} {c t : ℝ} {k : ℕ}

theorem summable_test (hc : 0 < c) (hx : x.Admits c t) (hk : 1 ≤ k) (n : ℕ) :
    Summable fun i => x.size i ^ k * peak c t (x.size i) ^ n := by
  refine Summable.of_nonneg_of_le
    (fun i => mul_nonneg (pow_nonneg (x.pos i).le _) (pow_nonneg (hx i) _)) ?_
    (x.summable_power hk)
  exact fun i => mul_le_of_le_one_right (pow_nonneg (x.pos i).le _)
    (pow_le_one₀ (hx i) (peak_le_one hc t _))

theorem test_succ (hc : 0 < c) (hx : x.Admits c t) (hk : 1 ≤ k) (n : ℕ) :
    x.test c t k (n+1) =
      (1 - c*t^2) * x.test c t k n + (2*c*t) * x.test c t (k+1) n -
        c * x.test c t (k+2) n := by
  have h₀ := (summable_test hc hx hk n).mul_left (1 - c*t^2)
  have h₁ := (summable_test hc hx (k := k+1) (by omega) n).mul_left (2*c*t)
  have h₂ := (summable_test hc hx (k := k+2) (by omega) n).mul_left c
  unfold test
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    ← h₀.tsum_add h₁, ← (h₀.add h₁).tsum_sub h₂]
  apply tsum_congr
  intro i
  simp only [pow_succ, peak]
  ring

/-- A finite window of power sums suffices to evaluate a polynomial test. -/
theorem test_eq (hc : 0 < c) (hx : x.Admits c t) (hy : y.Admits c t)
    (hk : 1 ≤ k) (n : ℕ)
    (h : ∀ j, k ≤ j → j ≤ k + 2*n → x.power j = y.power j) :
    x.test c t k n = y.test c t k n := by
  induction n generalizing k with
  | zero => simpa only [test, pow_zero, mul_one] using h k le_rfl (by omega)
  | succ n ih =>
    rw [test_succ hc hx hk, test_succ hc hy hk,
      ih hk (fun j hj hj' => h j hj (by omega)),
      ih (k := k+1) (by omega) (fun j hj hj' => h j (by omega) (by omega)),
      ih (k := k+2) (by omega) (fun j hj hj' => h j (by omega) (by omega))]

end AtomPerturbations.Tail
