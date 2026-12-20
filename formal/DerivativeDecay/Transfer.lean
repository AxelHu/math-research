import DerivativeDecay.Stopping

namespace DerivativeDecay

noncomputable section

variable {X J E : Type*} [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

open MeasureTheory

variable [MeasurableSpace X] {μ : Measure X} {I : Type*} [Fintype I]

namespace Block

variable {T : Block X J E} {s : Scale X} {A L e : ℝ}
  {h : X → ℝ} {F : X → E} {m b t a η : ℝ}

variable {P : Partition μ I}

omit [Fintype I] in
theorem Stopping.rate (D : Stopping s P L η m b t) :
    1 - b * (t / 25) ∈ Set.Ico (0 : ℝ) 1 := by
  have ht := D.size.1
  have hb := D.part.1
  have hu := mul_le_of_le_one_left ht.le D.part.2
  exact ⟨by linarith [D.size.2], by nlinarith [mul_pos hb ht]⟩

variable [IsProbabilityMeasure μ]

/-- A witness at every number of blocks. The loss sets are chosen anew
as the envelope and the vector change. -/
theorem envelopes (P₀ : T.Stationary μ) (R : T.Regular s A L e)
    (D : Stopping s P L η m b t) (W : T.Test P e a η)
    (C : Cone s A (fun _ => 1) F) (n : ℕ) :
    ∃ g : X → ℝ, Measurable g ∧ Cone s A g (T.twist^[n] F) ∧
      (∫ x, g x ^ 2 ∂μ) ≤ (1 - b * (t / 25)) ^ n := by
  induction n with
  | zero =>
    refine ⟨fun _ => 1, measurable_const, C, ?_⟩
    simp [integral_const]
  | succ n ih =>
    obtain ⟨h, hh, Ch, henergy⟩ := ih
    obtain ⟨g, hg, Cg, step⟩ := one_step P₀ R Ch hh D W
    rw [Function.iterate_succ_apply', pow_succ']
    exact ⟨g, hg, Cg, step.trans (mul_le_mul_of_nonneg_left henergy D.rate.1)⟩

/-- Uniform pointwise decay for any terminal test in the unit cone.
Only the lower mass of a stopping cylinder occurs in the prefactor. -/
theorem decay (P₀ : T.Stationary μ) (R : T.Regular s A L e)
    (D : Stopping s P L η m b t) (W : T.Test P e a η)
    (C : Cone s A (fun _ => 1) F) (n : ℕ) (x : X) :
    m * ‖T.twist^[n] F x‖ ^ 2 ≤ (1 + A) ^ 2 * (1 - b * (t / 25)) ^ n := by
  obtain ⟨g, hg, Cg, he⟩ := envelopes P₀ R D W C n
  have hi := integrable_square (μ := μ) hg (fun y => ⟨(Cg.pos y).le, Cg.unit y⟩)
  have hcomp : ∀ i, ∀ y ∈ P.cell i, ∀ z ∈ P.cell i,
      g y ^ 2 ≤ (1 + A) ^ 2 * g z ^ 2 := by
    intro i y hy z hz
    have hd := D.diam i y hy z hz
    have ha : 0 ≤ A := by linarith [R.wide']
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Cg.pos _).le
      ((Cg.ratio y z hd).trans (mul_le_mul_of_nonneg_right
        (by linarith [mul_le_of_le_one_right ha hd]) (Cg.pos _).le)) _
  have bound := P.pointwise_bound hi (fun _ => sq_nonneg _) (sq_nonneg _) D.mass hcomp x
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (norm_nonneg _) (Cg.bound x) 2) D.floor.le).trans
    (bound.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _)))

/-- In particular the terminal data can be a matrix field for an
arbitrary outer word, applied to any fixed unit vector. -/
theorem outer_decay (P₀ : T.Stationary μ) (R : T.Regular s A L e)
    (D : Stopping s P L η m b t) (W : T.Test P e a η)
    (U : X → E ≃ₗᵢ[ℝ] E)
    (hU : ∀ x y (v : E), s.d x y ≤ 1 →
      ‖U x v - U y v‖ ≤ L * s.d x y * ‖v‖)
    {q : E} (hq : ‖q‖ ≤ 1) (n : ℕ) (x : X) :
    m * ‖T.twist^[n] (fun z => U z q) x‖ ^ 2 ≤
      (1 + A) ^ 2 * (1 - b * (t / 25)) ^ n := by
  refine decay P₀ R D W ⟨fun _ => zero_lt_one, fun _ => le_rfl, ?_, ?_, ?_⟩ n x
  · intro y
    rwa [LinearIsometryEquiv.norm_map]
  · intro y z _
    have hn : 0 ≤ A := by linarith [R.wide']
    linarith [mul_nonneg hn (s.nn y z)]
  · intro y z hd
    have hcomp : L * s.d y z ≤ 2 * A * s.d y z :=
      mul_le_mul_of_nonneg_right (by linarith [R.wide, R.lip]) (s.nn _ _)
    exact (hU y z q hd).trans ((mul_le_of_le_one_right
      (mul_nonneg R.lip (s.nn _ _)) hq).trans (by linarith))

end Block

end
end DerivativeDecay
