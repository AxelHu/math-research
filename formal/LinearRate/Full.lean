import LinearRate.Guard
import LinearRate.Interior
import LinearRate.Shift

/-! The effective coefficient applies from the initial state, with no
smallness or burn-in condition. -/

noncomputable section

namespace LinearRate

open AnalyticSpectrum.Uncross MeasureTheory

theorem reciprocal_mono {A v w : ℝ} (hA : 0 < A) (hv : 0 ≤ v) (h : v ≤ w) :
    9*v/(3+root A v)^2 ≤ 9*w/(3+root A w)^2 := by
  let x := root A v
  let y := root A w
  have hx : 0 ≤ x := root_nonneg _ _
  have hy : 0 ≤ y := root_nonneg _ _
  have he : A*x^2 = v := root_value hA hv
  have he' : A*y^2 = w := root_value hA (hv.trans h)
  have hm : x ≤ y := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right h hA.le)
  have hh : x*(3+y) ≤ y*(3+x) := by linarith only [hm]
  have hb := pow_le_pow_left₀ (mul_nonneg hx (by positivity)) hh 2
  change 9*v/(3+x)^2 ≤ 9*w/(3+y)^2
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← he, ← he']
  linarith only [mul_le_mul_of_nonneg_left hb hA.le]

theorem reciprocal_floor {A v z w c : ℝ} (hA : 0 < A) (hz : 0 ≤ z)
    (h : z ≤ v) (hw : 0 ≤ w) (hb : z ≤ w^2*A) (hc : c * (3+w)^2 ≤ 9*z) :
    c ≤ 9*v/(3+root A v)^2 := by
  have hr : root A z ≤ w := (Real.sqrt_le_iff).mpr ⟨hw, (div_le_iff₀ hA).mpr hb⟩
  have hx := root_nonneg A z
  have hh : (3+root A z)^2 ≤ (3+w)^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith only [hr]) _
  have hu := (le_div_iff₀ (by positivity : 0 < (3+w)^2)).mpr hc
  exact hu.trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) hh).trans
    (reciprocal_mono hA hz h))

variable {X : Type*} [Lattice X] (D : Dimension X)
  [OrderTop X] [MeasurableSpace X] (op : Operations X) (μ : ProbabilityMeasure X)

theorem rank_two_large (hd : Measurable D.dim) (h : D.dim ⊤ = 2)
    (hs : 1/2 ≤ potential D μ) :
    potential D (op.uncross μ) ≤ 9 * potential D μ /
      (3 + root (adjusted (D.dim ⊤)) (potential D μ))^2 := by
  have ht := (internal_loss D op μ hd).1
  have hc := potential_internal D op (op.uncross μ) hd
  rw [h, Nat.cast_ofNat] at ht
  rw [h, show 2/2 = (1:ℕ) by decide, Nat.cast_one, one_mul] at hc
  have hh : internal D (op.uncross μ) ≤ 1/2 := by linarith only [ht, hs]
  have hu := hc.trans (pow_le_pow_left₀ (internal_nonneg D _) hh 2)
  refine hu.trans (reciprocal_floor (adjusted_pos (by omega)) (by norm_num) hs
    (by norm_num : (0:ℝ) ≤ 9/8) ?_ (by norm_num))
  rw [adjusted, h, effective_two]
  norm_num

theorem rank_three_large (hd : Measurable D.dim) (h : D.dim ⊤ = 3)
    (hs : 3/4 ≤ potential D μ) :
    potential D (op.uncross μ) ≤ 9 * potential D μ /
      (3 + root (adjusted (D.dim ⊤)) (potential D μ))^2 := by
  have ht := (internal_loss D op μ hd).2
  have hc := potential_internal D op (op.uncross μ) hd
  rw [h, show 3/2 = (1:ℕ) by decide, Nat.cast_one] at ht hc
  rw [one_mul] at hc
  have hh : internal D (op.uncross μ) ≤ 5/8 := by linarith only [ht, hs]
  have hu := hc.trans (pow_le_pow_left₀ (internal_nonneg D _) hh 2)
  refine hu.trans (reciprocal_floor (adjusted_pos (by omega)) (by norm_num) hs
    (by norm_num : (0:ℝ) ≤ 1) ?_ (by norm_num))
  have hb := effective_ge_three (by omega : 3 ≤ D.dim ⊤)
  rw [h, Nat.cast_ofNat] at hb
  rw [adjusted, h]
  linarith only [hb]

theorem rank_four_large (hd : Measurable D.dim) (h : D.dim ⊤ = 4)
    (hs : 7/5 ≤ potential D μ) :
    potential D (op.uncross μ) ≤ 9 * potential D μ /
      (3 + root (adjusted (D.dim ⊤)) (potential D μ))^2 := by
  have ht := (internal_loss D op μ hd).1
  have hc := potential_internal D op (op.uncross μ) hd
  rw [h, Nat.cast_ofNat] at ht
  rw [h, show 4/2 = (2:ℕ) by decide, Nat.cast_ofNat] at hc
  have hh : internal D (op.uncross μ) ≤ 3/5 := by linarith only [ht, hs]
  have hu := hc.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (internal_nonneg D _) hh 2) (by norm_num))
  refine hu.trans (reciprocal_floor (adjusted_pos (by omega)) (by norm_num) hs
    (by norm_num : (0:ℝ) ≤ 1) ?_ (by norm_num))
  have hb := effective_ge_four (by omega : 4 ≤ D.dim ⊤)
  rw [h, Nat.cast_ofNat] at hb
  rw [adjusted, h]
  linarith only [hb]

theorem full_contraction (hd : Measurable D.dim) (h : 2 ≤ D.dim ⊤) :
    potential D (op.uncross μ) ≤ 9 * potential D μ /
      (3 + root (adjusted (D.dim ⊤)) (potential D μ))^2 := by
  by_cases h2 : D.dim ⊤ = 2
  · rcases le_total (potential D μ) (1/2) with hs | hs
    · exact rank_two_small D op μ hd h2 hs
    exact rank_two_large D op μ hd h2 hs
  by_cases h3 : D.dim ⊤ = 3 ∧ 3/4 ≤ potential D μ
  · exact rank_three_large D op μ hd h3.1 h3.2
  by_cases h4 : D.dim ⊤ = 4 ∧ 7/5 ≤ potential D μ
  · exact rank_four_large D op μ hd h4.1 h4.2
  exact regular_contraction D op μ hd (by omega)
    (fun he => le_of_not_ge fun hg => h3 ⟨he, hg⟩)
    (fun he => le_of_not_ge fun hg => h4 ⟨he, hg⟩)

theorem full_shift (hd : Measurable D.dim) (h : 2 ≤ D.dim ⊤) (n : ℕ)
    {s : ℝ} (hs : 0 < s) (ha : s^2 * potential D (op.iterate μ n) ≤ 9 * adjusted (D.dim ⊤))
    (k : ℕ) :
    potential D (op.iterate μ (k+n)) ≤ 9 * adjusted (D.dim ⊤) / ((k:ℝ) + s)^2 := by
  let v := fun i => potential D (op.iterate μ (i+n))
  have h0 : s^2 * v 0 ≤ 9 * adjusted (D.dim ⊤) := by simpa only [v, Nat.zero_add] using ha
  apply shifted_quadratic (v := v) (adjusted_pos h) hs (fun _ => potential_nonneg D _) h0 _ k
  intro i
  unfold v
  rw [show i+1+n = i+n+1 by omega, op.iterate_succ]
  exact full_contraction D op _ hd h

include op in
theorem shift_two (hd : Measurable D.dim) (h : 2 ≤ D.dim ⊤) :
    (2:ℝ)^2 * potential D μ ≤ 9 * adjusted (D.dim ⊤) := by
  unfold adjusted
  linarith only [twice_potential_le D op μ hd, effective_ge_two h]

theorem full_potential (hd : Measurable D.dim) (h : 2 ≤ D.dim ⊤) (n : ℕ) :
    potential D (op.iterate μ n) ≤ 9 * adjusted (D.dim ⊤) / ((n:ℝ) + 2)^2 := by
  simpa only [Nat.add_zero] using full_shift D op μ hd h 0 (by norm_num : (0:ℝ) < 2)
    (shift_two D op (op.iterate μ 0) hd h) n

theorem full_crossing (hd : Measurable D.dim) (h : 2 ≤ D.dim ⊤) (n : ℕ) :
    op.crossingProbability μ n ≤ 9 * adjusted (D.dim ⊤) / ((n:ℝ) + 2)^2 :=
  (crossing_le D op (op.iterate μ n) hd).trans (full_potential D op μ hd h n)

def initialShift : ℝ := Real.sqrt (9 * adjusted (D.dim ⊤) / potential D μ)

include op in
theorem initial_conditions (hd : Measurable D.dim) (h : 2 ≤ D.dim ⊤) (hv : 0 < potential D μ) :
    2 ≤ initialShift D μ ∧ (initialShift D μ)^2 * potential D μ = 9 * adjusted (D.dim ⊤) := by
  have ha := adjusted_pos h
  have hs : 0 ≤ initialShift D μ := Real.sqrt_nonneg _
  have he : (initialShift D μ)^2 * potential D μ = 9 * adjusted (D.dim ⊤) := by
    rw [initialShift, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hv.ne']
  refine ⟨compare_square hs ?_, he⟩
  apply le_of_mul_le_mul_right _ hv
  rw [he]
  exact shift_two D op μ hd h

theorem full_current (hd : Measurable D.dim) (h : 2 ≤ D.dim ⊤) (n k : ℕ)
    (hv : 0 < potential D (op.iterate μ n)) :
    potential D (op.iterate μ (k+n)) ≤ 9 * adjusted (D.dim ⊤) /
      ((k:ℝ) + initialShift D (op.iterate μ n))^2 := by
  obtain ⟨hs, ha⟩ := initial_conditions D op _ hd h hv
  exact full_shift D op μ hd h n (lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) hs) ha.le k

end LinearRate
