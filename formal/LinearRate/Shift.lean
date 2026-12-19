import LinearRate.Contraction

/-! Iterating the reciprocal square-root estimate with an arbitrary
admissible shift. This includes the maximal shift from the current law. -/

noncomputable section

namespace LinearRate

open AnalyticSpectrum.Uncross MeasureTheory

theorem compare_square {x y : ℝ} (hy : 0 ≤ y) (h : x^2 ≤ y^2) : x ≤ y := by
  by_contra! hh
  have hp : 0 < x+y := by linarith only [hy, hh]
  linarith only [h, mul_pos (sub_pos.mpr hh) hp]

theorem root_contraction {A v w : ℝ} (hA : 0 < A) (hv : 0 ≤ v) (hw : 0 ≤ w)
    (h : w ≤ 9 * v / (3 + root A v)^2) :
    (3 + root A v) * root A w ≤ 3 * root A v := by
  have hx := root_nonneg A v
  apply compare_square (by positivity)
  apply le_of_mul_le_mul_left _ hA
  have hh := (le_div_iff₀ (by positivity : 0 < (3 + root A v)^2)).mp h
  have hy := root_value hA hw
  have hz := root_value hA hv
  linarith only [hh, congrArg (fun a => a * (3 + root A v)^2) hy, hz]

theorem shift_iteration {x : ℕ → ℝ} {s : ℝ} (hs : 0 < s)
    (hx : ∀ i, 0 ≤ x i)
    (h0 : s*x 0 ≤ 3)
    (h : ∀ i, (3 + x i)*x (i+1) ≤ 3*x i) (k : ℕ) :
    ((k:ℝ) + s)*x k ≤ 3 := by
  induction k with
  | zero => simpa only [Nat.cast_zero, zero_add] using h0
  | succ k ih =>
    have hp : 0 < 3 + x k := by linarith only [hx k]
    rw [Nat.cast_add, Nat.cast_one]
    apply le_of_mul_le_mul_left _ hp
    have hh := mul_le_mul_of_nonneg_left (h k) (by positivity : 0 ≤ (k:ℝ) + 1 + s)
    linarith only [hh, ih]

theorem shifted_quadratic {v : ℕ → ℝ} {A s : ℝ} (hA : 0 < A) (hs : 0 < s)
    (hv : ∀ i, 0 ≤ v i) (h0 : s^2 * v 0 ≤ 9*A)
    (h : ∀ i, v (i+1) ≤ 9*v i / (3 + root A (v i))^2) (k : ℕ) :
    v k ≤ 9*A / ((k:ℝ) + s)^2 := by
  let x := fun i => root A (v i)
  have hx (i : ℕ) : 0 ≤ x i := root_nonneg _ _
  have he (i : ℕ) : A * x i ^ 2 = v i := root_value hA (hv i)
  have hh : s*x 0 ≤ 3 := by
    apply compare_square (by norm_num)
    apply le_of_mul_le_mul_left _ hA
    rw [← he 0] at h0
    linarith only [h0]
  have hu := shift_iteration hs hx hh
    (fun i => root_contraction hA (hv i) (hv (i+1)) (h i)) k
  have hsq := pow_le_pow_left₀
    (mul_nonneg (by positivity : 0 ≤ (k:ℝ) + s) (hx k)) hu 2
  rw [le_div_iff₀ (by positivity), ← he k]
  linarith only [mul_le_mul_of_nonneg_left hsq hA.le]

variable {X : Type*} [Lattice X] (D : Dimension X)
  [OrderTop X] [MeasurableSpace X] (op : Operations X) (μ : ProbabilityMeasure X)

theorem shifted_potential (hd : Measurable D.dim) (h : 0 < D.dim ⊤) (n : ℕ)
    {s : ℝ} (hs : 0 < s) (ha : s^2 * potential D (op.iterate μ n) ≤ 9 * halfRank D)
    (k : ℕ) :
    potential D (op.iterate μ (k+n)) ≤ 9 * halfRank D / ((k:ℝ) + s)^2 := by
  let v := fun i => potential D (op.iterate μ (i+n))
  have h0 : s^2 * v 0 ≤ 9 * halfRank D := by simpa only [v, Nat.zero_add] using ha
  apply shifted_quadratic (v := v) (halfRank_pos D h) hs (fun _ => potential_nonneg D _) h0 _ k
  intro i
  unfold v
  rw [show i+1+n = i+n+1 by omega, op.iterate_succ]
  exact (contraction D op _ hd h).1

theorem uniform_current (hd : Measurable D.dim) (h : 0 < D.dim ⊤) (n k : ℕ)
    (hv : 0 < potential D (op.iterate μ n)) :
    potential D (op.iterate μ (k+n)) ≤ 9 * halfRank D /
      ((k:ℝ) + 3 * Real.sqrt (halfRank D / potential D (op.iterate μ n)))^2 := by
  have hA := halfRank_pos D h
  apply shifted_potential D op μ hd h n (by positivity) _ k
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  field_simp
  norm_num

theorem uniform_potential (hd : Measurable D.dim) (h : 0 < D.dim ⊤) (n : ℕ) :
    potential D (op.iterate μ n) ≤ 9 * halfRank D / ((n:ℝ) + 3)^2 := by
  have h0 : (3:ℝ)^2 * potential D (op.iterate μ 0) ≤ 9 * halfRank D := by
    linarith only [potential_half D op (op.iterate μ 0) hd]
  simpa only [Nat.add_zero] using shifted_potential D op μ hd h 0 (by norm_num) h0 n

theorem uniform_crossing (hd : Measurable D.dim) (h : 0 < D.dim ⊤) (n : ℕ) :
    op.crossingProbability μ n ≤ 9 * halfRank D / ((n:ℝ) + 3)^2 :=
  (crossing_le D op (op.iterate μ n) hd).trans (uniform_potential D op μ hd h n)

end LinearRate
