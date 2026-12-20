import DerivativeDecay.TwoTails

namespace DerivativeDecay

noncomputable section

variable {X J E : Type*} [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]


namespace Block

variable {T : Block X J E} {s : Scale X} {A L e : ℝ}
  {D : X → ℝ} {F : X → E} {ε u : ℝ}

/-- Comparison in total variation for a positive terminal factor. -/
theorem compare_mass (T : Block X J E)
    (hD : ∀ z, D z ∈ Set.Icc (0 : ℝ) 1)
    (x y : X) (hw : ∀ j, |T.p y j - T.p x j| ≤ ε * T.p x j)
    (hd : ∀ j, |D (T.pre j y) - D (T.pre j x)| ≤ ε) :
    ∑ j, |T.density D y j - T.density D x j| ≤ 2 * ε := by
  calc
    _ ≤ ∑ j, 2 * ε * T.p x j := by
      refine Finset.sum_le_sum fun j _ => ?_
      have heq : T.density D y j - T.density D x j =
          (T.p y j - T.p x j) * D (T.pre j y) +
          T.p x j * (D (T.pre j y) - D (T.pre j x)) := by
        unfold density
        ring
      rw [heq]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (T.pos x j).le,
        abs_of_nonneg (hD _).1]
      have hw' := (mul_le_of_le_one_right (abs_nonneg _) (hD (T.pre j y)).2).trans (hw j)
      linarith only [hw', mul_le_mul_of_nonneg_left (hd j) (T.pos x j).le]
    _ = _ := by rw [← Finset.mul_sum, T.total, mul_one]

theorem terminal_cone (W : T.Regular s A L e)
    (hD : ∀ x, D x ∈ Set.Icc (0 : ℝ) 1)
    (hd : ∀ x y, s.d x y ≤ 1 → |D x - D y| ≤ L * s.d x y)
    (hF : ∀ x, ‖F x‖ ≤ 1)
    (hf : ∀ x y, s.d x y ≤ 1 → ‖F x - F y‖ ≤ L * s.d x y) :
    Cone s A (fun _ => 1) (fun x => D x • F x) := by
  have hA : 0 ≤ A := by linarith [W.wide']
  refine ⟨fun _ => zero_lt_one, fun _ => le_rfl, ?_, ?_, ?_⟩
  · intro x
    rw [norm_smul, Real.norm_of_nonneg (hD x).1]
    exact (mul_le_of_le_one_right (hD _).1 (hF x)).trans (hD _).2
  · intro x y _
    linarith [mul_nonneg hA (s.nn x y)]
  · intro x y hxy
    have hstep := norm_sub_le_norm_sub_add_norm_sub (D x • F x) (D x • F y) (D y • F y)
    rw [← smul_sub, ← sub_smul, norm_smul, norm_smul, Real.norm_of_nonneg (hD x).1,
      Real.norm_eq_abs] at hstep
    have ha := (mul_le_of_le_one_left (norm_nonneg _) (hD x).2).trans (hf x y hxy)
    have hb := (mul_le_of_le_one_right (abs_nonneg _) (hF y)).trans (hd x y hxy)
    linarith only [hstep, ha, hb, mul_le_mul_of_nonneg_right
      (by linarith [W.wide, W.lip] : L ≤ A) (s.nn x y)]

open MeasureTheory

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {I : Type*} [Fintype I] {P : Partition μ I} {m b t η : ℝ}
    [Nonempty J] {N : ℕ}

/-- Pass through an arbitrary number of whole blocks and the
remainder using the word identities and only one-step stationarity. -/
theorem terminal_decay (P₀ : T.Stationary μ) (W : (T.words (N + 1)).Regular s A L e)
    (S : Stopping s P L η m b t) {a : ℝ} (test : (T.words (N + 1)).Test P e a η)
    (hD : ∀ x, D x ∈ Set.Icc (0 : ℝ) 1)
    (hd : ∀ x y, s.d x y ≤ 1 → |D x - D y| ≤ L * s.d x y)
    (hF : ∀ x, ‖F x‖ ≤ 1)
    (hf : ∀ x y, s.d x y ≤ 1 → ‖F x - F y‖ ≤ L * s.d x y)
    (l : ℕ) (x : X) :
    ‖T.twist^[l] (fun z => D z • F z) x‖ ≤
      Real.sqrt ((1 + A) ^ 2 * (1 - b * (t / 25)) ^ (l / (N + 1)) / m) := by
  have C := terminal_cone W hD hd hF hf
  have bound (z : X) :
      ‖(T.words (N + 1)).twist^[l / (N + 1)] (fun z => D z • F z) z‖ ≤
        Real.sqrt ((1 + A) ^ 2 * (1 - b * (t / 25)) ^ (l / (N + 1)) / m) := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ S.floor, mul_comm]
    exact decay (P₀.words _) W S test C _ z
  have step := T.preserves_bound bound (l % (N + 1)) x
  rw [words_twist, ← Function.iterate_mul, ← Function.iterate_add_apply,
    Nat.mod_add_div] at step
  exact step


end Block

end
end DerivativeDecay
