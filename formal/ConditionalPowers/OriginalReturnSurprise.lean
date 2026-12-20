import ConditionalPowers.EntropyObservations

/-! A finite upper entropy estimate. The auxiliary masses q need not
be probabilities. They will be neighbourhood masses of grid cells.
A uniform floor controls the cost of the exceptional observations. -/

noncomputable section
open Set Real MeasureTheory
namespace ConditionalPowers.OriginalReturnInformation
open EntropyObservations EntropyFromLabels MeasureLabelEntropy

theorem sh_cost {p q A : ℝ} (hp : 0 ≤ p) (hq : exp (-A) ≤ q) :
    sh p ≤ p*A + q := by
  by_cases hz : p = 0
  · simpa [hz,sh] using (exp_pos (-A)).le.trans hq
  have pos : 0 < p := hp.lt_of_ne (Ne.symm hz)
  have h := log_le_sub_one_of_pos (div_pos (exp_pos (-A)) pos)
  rw [log_div (exp_pos _).ne' hz,log_exp] at h
  have e := mul_le_mul_of_nonneg_left h hp
  rw [mul_sub,mul_sub,mul_div_cancel₀ _ hz,mul_one] at e
  unfold sh
  linarith

variable {I X : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace X]

def charge [DecidableEq I] (p : I → ℝ) (W : I → Finset I) (i : I) : ℝ :=
  ∑ j, if i ∈ W j then p j else 0

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
theorem charge_total [DecidableEq I] (p : I → ℝ) (hp : ∀ i, 0 ≤ p i)
    (sum : ∑ i, p i = 1) (W : I → Finset I) {M : ℝ} (hw : ∀ i, ((W i).card : ℝ) ≤ M) :
    ∑ i, charge p W i ≤ M := by
  unfold charge
  rw [Finset.sum_comm]
  calc
    _ = ∑ j, ((W j).card : ℝ)*p j := by
      apply Finset.sum_congr rfl
      intro j _
      rw [←Finset.sum_filter]
      simp
    _ ≤ ∑ j, M*p j := Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hw j) (hp j)
    _ = M := by rw [←Finset.mul_sum,sum,mul_one]

theorem entropy_ceiling (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → I) (hf : Measurable f) (q : I → ℝ) (hq : ∀ i, 0 ≤ q i)
    {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B) :
    entropy μ f ≤ A + (∑ i, q i) + μ.real {x | exp (-A) ≤ q (f x)}ᶜ * B +
      Fintype.card I * exp (-B) := by
  classical
  let G := {x | exp (-A) ≤ q (f x)}
  have mg : MeasurableSet G :=
    measurableSet_le measurable_const ((measurable_of_finite q).comp hf)
  let p := labelProbability μ f
  let s (i : I) := μ.real (Gᶜ ∩ f ⁻¹' {i})
  have point (i) : sh (p i) ≤ p i*A + q i + s i*B + exp (-B) := by
    by_cases h : exp (-A) ≤ q i
    · exact ((sh_cost measureReal_nonneg h).trans
        (le_add_of_nonneg_right (mul_nonneg measureReal_nonneg hb))).trans
        (le_add_of_nonneg_right (exp_pos _).le)
    have sub : f ⁻¹' {i} ⊆ Gᶜ := by
      intro x hx
      change f x = i at hx
      change ¬ exp (-A) ≤ q (f x)
      rwa [hx]
    have he : s i = p i := by
      unfold s
      rw [inter_eq_self_of_subset_right sub]
      rfl
    rw [he]
    have low : 0 ≤ p i*A := mul_nonneg measureReal_nonneg ha
    have e : sh (p i) ≤ p i*B + exp (-B) := sh_cost measureReal_nonneg le_rfl
    linarith [hq i]
  have eq : ∑ i, s i = μ.real Gᶜ := sum_measured_fibers μ f hf _ mg.compl
  have total : ∑ i, p i = 1 := label_total μ f hf
  have e := Finset.sum_le_sum (s := Finset.univ) fun i _ => point i
  simp only [Finset.sum_add_distrib,←Finset.sum_mul,total,eq,one_mul,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at e
  exact e

end ConditionalPowers.OriginalReturnInformation
