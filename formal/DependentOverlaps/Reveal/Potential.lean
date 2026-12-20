import DependentOverlaps.Reveal.Average

/-!
An exact finite telescoping estimate. Unlike a dyadic partition this
does not lose a factor in the exponential dependence on the entropy cap.
-/

noncomputable section
namespace DependentOverlaps.Reveal

variable {n : ℕ} {a B : ℝ} {u k : ℕ → ℝ}

/-- The rate forced by the averaged entropy inequalities. -/
def coefficient (a B : ℝ) := a * Real.exp (-B / a)

theorem coefficient_pos (ha : 0 < a) (B : ℝ) : 0 < coefficient a B :=
  mul_pos ha (Real.exp_pos _)

theorem CutBounds.potential_step (h : CutBounds n a B u k) {i : ℕ} (hi : i < n) :
    a * ((i : ℝ)+1) * Real.exp (-u (i+1) / a) - a * i * Real.exp (-u i / a) ≤
      k i - k (i+1) := by
  have hz := mul_le_mul_of_nonneg_left
    (Real.add_one_le_exp ((u (i+1) - u i) / a)) h.positive.le
  rw [mul_add, mul_div_cancel₀ _ h.positive.ne', mul_one] at hz
  have hstep : a * ((i : ℝ)+1) - a * i * Real.exp ((u (i+1) - u i) / a) ≤
      k i - k (i+1) := by
    linarith only [h.step i hi, mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hsmall := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (h.entropy (i+1) hi).1) h.positive.le)
  have he : Real.exp (-u i / a) =
      Real.exp ((u (i+1) - u i) / a) * Real.exp (-u (i+1) / a) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he, ← mul_assoc, ← sub_mul]
  exact (mul_le_mul_of_nonneg_right hstep (Real.exp_pos _).le).trans
    (mul_le_of_le_one_right (sub_nonneg.mpr (h.decrease i hi)) hsmall)

theorem CutBounds.direct (h : CutBounds n a B u k) : coefficient a B * n ≤ k 0 := by
  have hsum (i : ℕ) (hi : i ≤ n) :
      a * i * Real.exp (-u i / a) ≤ k 0 - k i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h₁ := h.potential_step (i := i) hi
      rw [Nat.cast_succ]
      linarith only [h₁, ih (by omega)]
  have he := Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (neg_le_neg (h.entropy n le_rfl).2) h.positive.le)
  unfold coefficient
  linarith only [hsum n le_rfl, h.kl n le_rfl,
    mul_le_mul_of_nonneg_left he (mul_nonneg h.positive.le (Nat.cast_nonneg n))]

theorem SectionBounds.direct {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {f g : Finset ι → ℝ} (h : SectionBounds s a B f g)
    {p : ℝ} (hp : 0 < p) (hcost : g ∅ = -Real.log p) :
    p ≤ Real.exp (-(coefficient a B * s.card)) := by
  have hc := h.average.normalize.direct
  rw [layer_zero, hcost] at hc
  calc
    p = Real.exp (Real.log p) := (Real.exp_log hp).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith only [hc])

end DependentOverlaps.Reveal
