import CutOverlaps.PriceLedger

/-! Quantitative two-sided change of law at one terminal depth.
No multiplier, spelling or history likelihood ratio needs an
a priori uniform bound. -/

noncomputable section
open MeasureTheory Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Ledger
open Real

theorem rescale {K A B R T : ℝ} (one : 1 ≤ K)
    (nn : 0 ≤ K⁻¹*B) (lim : K⁻¹*B ≤ T)
    (bound : ∀ v : ℝ, v*(K⁻¹*A) ≤ (exp v-1)*(K⁻¹*B)+R) :
    |A-B| ≤ T+K^2*R := by
  have po : 0 < K := zero_lt_one.trans_le one
  have sm := inv_le_one_of_one_le₀ one
  have h (v : ℝ) (hv : |v| ≤ 1) :
      v*(K⁻¹*A)-v*(K⁻¹*B) ≤ v^2*T+R := by
    have s := Real.abs_exp_sub_one_sub_id_le hv
    have e := mul_le_mul_of_nonneg_right ((le_abs_self _).trans s) nn
    linarith only [e,bound v,mul_le_mul_of_nonneg_left lim (sq_nonneg v)]
  rw [abs_le]
  constructor
  · have a := h (-K⁻¹) (by rw [abs_neg,abs_of_pos (inv_pos.mpr po)]; exact sm)
    field_simp at a
    linarith only [a]
  have a := h K⁻¹ (by rw [abs_of_pos (inv_pos.mpr po)]; exact sm)
  field_simp at a
  linarith only [a]

variable {F : Type*} [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype F] {P Q : Measure F} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {D : ℕ → Cells F} {s : ℕ} {K : ℝ}

theorem exchange {g : ℕ → F → ℝ}
    (dom : Predict.covers P Q)
    (nest : ∀ i j, i ≤ j → (D j).refines (D i))
    (live : ∀ t x, 0 < Q.real ((D t).atPoint x))
    (hs : 0 < s) (one : 1 ≤ K)
    (bounded : ∀ t x, 0 ≤ g t x ∧ g t x ≤ K)
    (seen : History.adapted g D (s := s)) (T : ℕ) :
    |total P T g-total P T (mix Q D g)| ≤ T+K^2*(s*Predict.cost P Q) := by
  have pos := zero_lt_one.trans_le one
  let f (t : ℕ) (x : F) := K⁻¹*g t x
  have unit (t x) : 0 ≤ f t x ∧ f t x ≤ 1 :=
    ⟨mul_nonneg (inv_pos.mpr pos).le (bounded t x).1,
      (inv_mul_le_iff₀ pos).mpr (by simpa using (bounded t x).2)⟩
  have known : History.adapted f D (s := s) :=
    fun t x y hy => congrArg (K⁻¹*·) (seen t x y hy)
  have e : History.forecast Q D f = fun t x => K⁻¹*mix Q D g t x := by
    funext t x
    rw [mix,←avg_scale,avg,Kernel.mean Q _ (live t x)]
    rfl
  have lo (t x) : 0 ≤ K⁻¹*mix Q D g t x := by
    rw [mix,←avg_scale,←avg_fixed Q (D t) x 0]
    exact avg_mono Q (live t x) fun y _ => (unit t y).1
  have hi (t x) : K⁻¹*mix Q D g t x ≤ 1 := by
    rw [mix,←avg_scale,←avg_fixed Q (D t) x 1]
    exact avg_mono Q (live t x) fun y _ => (unit t y).2
  apply rescale one
  · rw [←scale]
    exact sum_nonneg fun t _ => integral_nonneg fun x => lo t x
  · rw [←scale]
    exact (bound P T (fun t _ x => hi t x)).trans_eq (mul_one _)
  intro v
  have h := History.exchange hs dom nest live unit known v T
  rw [e] at h
  unfold f at h
  rw [←scale P T K⁻¹ g,←scale P T K⁻¹ (mix Q D g)]
  exact h

end CutOverlaps.Dictionary.Ledger
