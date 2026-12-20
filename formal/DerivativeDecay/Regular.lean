import DerivativeDecay.Block

/-!
# Transport of a quadratic envelope

The scale d is the frequency-normalized Hölder distance. Only pairs at
distance at most one are compared. We use a relative bound 1 + A d
in place of an exponential bound. The two define cones with comparable
constants on this range.
-/

namespace DerivativeDecay

noncomputable section

variable {X J E : Type*} [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Scale (X : Type*) where
  d : X → X → ℝ
  nn : ∀ x y, 0 ≤ d x y
  symm : ∀ x y, d x y = d y x

structure Cone (s : Scale X) (A : ℝ) (h : X → ℝ) (F : X → E) : Prop where
  pos : ∀ x, 0 < h x
  unit : ∀ x, h x ≤ 1
  bound : ∀ x, ‖F x‖ ≤ h x
  ratio : ∀ x y, s.d x y ≤ 1 → h x ≤ (1 + A * s.d x y) * h y
  osc : ∀ x y, s.d x y ≤ 1 → ‖F x - F y‖ ≤ A * s.d x y * (h x + h y)

namespace Block

/-- The common block length pays for prefix contraction, the frequency
threshold pays for the relative variation of the weights. -/
structure Regular (T : Block X J E) (s : Scale X) (A L e : ℝ) : Prop where
  small : e ∈ Set.Icc (0 : ℝ) 1
  lip : 0 ≤ L
  wide : 16 + 4 * L ≤ A
  prepend : ∀ x y j, s.d x y ≤ 1 → A * s.d (T.pre j x) (T.pre j y) ≤ e * s.d x y
  weight : ∀ x y j, s.d x y ≤ 1 →
    |T.p x j - T.p y j| ≤ e * s.d x y * T.p x j
  matrix : ∀ x y j (v : E), s.d x y ≤ 1 →
    ‖T.M x j v - T.M y j v‖ ≤ L * s.d x y * ‖v‖

variable {T : Block X J E} {s : Scale X} {A L e : ℝ}
  {h : X → ℝ} {F : X → E} (R : T.Regular s A L e)

namespace Regular

include R

omit [Nonempty J] in
theorem wide' : 16 ≤ A := by linarith [R.wide, R.lip]

omit [Nonempty J] in
theorem tiny (x y : X) (hd : s.d x y ≤ 1) :
    e * s.d x y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg R.small.1 (s.nn _ _),
    (mul_le_of_le_one_left (s.nn _ _) R.small.2).trans hd⟩

omit [Nonempty J] in
theorem local_pre (x y : X) (j : J) (hd : s.d x y ≤ 1) :
    s.d (T.pre j x) (T.pre j y) ≤ 1 :=
  (le_mul_of_one_le_left (s.nn _ _) (by linarith [R.wide'] : 1 ≤ A)).trans
    ((R.prepend x y j hd).trans (R.tiny x y hd).2)

omit [Nonempty J] in
theorem weight_ratio (x y : X) (j : J) (hd : s.d x y ≤ 1) :
    T.p x j ≤ (1 + e * s.d x y) * T.p y j := by
  have hw := R.weight y x j (by rwa [s.symm])
  rw [s.symm y, abs_sub_comm] at hw
  linarith [le_abs_self (T.p x j - T.p y j)]

omit [Nonempty J] in
theorem pre_ratio (C : Cone s A h F) (x y : X) (j : J) (hd : s.d x y ≤ 1) :
    h (T.pre j x) ≤ (1 + e * s.d x y) * h (T.pre j y) := by
  exact (C.ratio _ _ (R.local_pre x y j hd)).trans
    (mul_le_mul_of_nonneg_right (by linarith [R.prepend x y j hd]) (C.pos _).le)

omit [Nonempty J] in
theorem pre_osc (C : Cone s A h F) (x y : X) (j : J) (hd : s.d x y ≤ 1) :
    ‖F (T.pre j x) - F (T.pre j y)‖ ≤
      e * s.d x y * (h (T.pre j x) + h (T.pre j y)) := by
  exact (C.osc _ _ (R.local_pre x y j hd)).trans
    (mul_le_mul_of_nonneg_right (R.prepend x y j hd)
      (add_pos (C.pos _) (C.pos _)).le)

theorem rms_ratio (C : Cone s A h F) (x y : X) (hd : s.d x y ≤ 1) :
    T.rms h x ≤ (1 + 4 * (e * s.d x y)) * T.rms h y := by
  obtain ⟨hn, hu⟩ := R.tiny x y hd
  have hy := T.rms_pos C.pos y
  apply Real.sqrt_le_iff.mpr
  refine ⟨mul_nonneg (by linarith) hy.le, ?_⟩
  rw [mul_pow, T.rms_sq, average, average, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have pc := T.pos y j
  have ph := C.pos (T.pre j x)
  calc
    _ ≤ ((1 + e * s.d x y) * T.p y j) *
        ((1 + e * s.d x y) * h (T.pre j y)) ^ 2 :=
      mul_le_mul (R.weight_ratio x y j hd)
        (pow_le_pow_left₀ ph.le (R.pre_ratio C x y j hd) 2) (sq_nonneg _)
        (mul_nonneg (by linarith) pc.le)
    _ = (1 + e * s.d x y) ^ 3 * (T.p y j * h (T.pre j y) ^ 2) := by ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg pc.le (sq_nonneg _))
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (e * s.d x y))]

end Regular

end Block

end
end DerivativeDecay
