import FibreEntropy.Alphabet
import FibreEntropy.Decoder
import Mathlib.MeasureTheory.Function.Floor

/-!
# Carry cost for invariant Borel probabilities

A probability on real representatives induces the circle law via fract.
Invariance is stated as equality of the two pushed measures. Periodic
test functions can then be integrated on any choice of representatives.
-/

open MeasureTheory Real TwoStrips

namespace FibreEntropy
noncomputable section

def Invariant (μ : Measure ℝ) (P : ℕ) : Prop :=
  μ.map (fun x => Int.fract ((P : ℝ)*x)) = μ.map Int.fract

def energy (μ : Measure ℝ) : ℝ := ∫ x, sqDist x ∂μ

variable {μ : Measure ℝ} {P Q a : ℕ}

theorem energy_nonneg (μ : Measure ℝ) : 0 ≤ energy μ :=
  integral_nonneg fun _ => sq_nonneg _

theorem measurable_sq : Measurable sqDist := by
  have hr : Measurable (fun x : ℝ => round x) := by
    simp only [round_eq]
    exact (measurable_id.add measurable_const).floor
  have hc : Measurable centered :=
    measurable_id.sub ((measurable_of_countable (fun n : ℤ => (n : ℝ))).comp hr)
  exact hc.pow_const 2

theorem periodic_fract {f : ℝ → ℝ} (hf : CircleFunction f) (x : ℝ) :
    f (Int.fract x) = f x :=
  hf _ _ ⟨-⌊x⌋, by rw [Int.fract_sub_self, Int.cast_neg]⟩

theorem Invariant.test (h : Invariant μ P) {f : ℝ → ℝ}
    (hf : CircleFunction f) (hm : Measurable f) :
    (∫ x, f (P*x) ∂μ) = ∫ x, f x ∂μ := by
  have h₁ : Measurable (fun x : ℝ => Int.fract ((P : ℝ)*x)) :=
    (measurable_const.mul measurable_id).fract
  have h₂ : Measurable (Int.fract : ℝ → ℝ) := measurable_id.fract
  have he := congrArg (fun ν : Measure ℝ => ∫ y, f y ∂ν) h
  dsimp only at he
  rw [integral_map h₁.aemeasurable hm.aestronglyMeasurable,
    integral_map h₂.aemeasurable hm.aestronglyMeasurable] at he
  simpa only [periodic_fract hf] using he

theorem measurable_site (P Q i j : ℕ) : Measurable (site P Q i j) :=
  measurable_sq.comp (measurable_const.mul measurable_id)

theorem periodic_site (P Q i j : ℕ) : CircleFunction (site P Q i j) := by
  unfold site
  simpa only [Int.cast_natCast, Int.cast_mul, Int.cast_pow, Nat.cast_mul, Nat.cast_pow] using
    sqDist_circle.scale ((P^i * Q^j : ℕ) : ℤ)

theorem integral_site (hP : Invariant μ P) (hQ : Invariant μ Q) (i j : ℕ) :
    (∫ x, site P Q i j x ∂μ) = energy μ := by
  induction i with
  | zero =>
    induction j with
    | zero => simp [site, energy]
    | succ j ih =>
      rw [← ih, ← hQ.test (periodic_site P Q 0 j) (measurable_site _ _ _ _)]
      simp only [site, pow_succ, mul_assoc]
  | succ i ih =>
    rw [← ih, ← hP.test (periodic_site P Q i j) (measurable_site _ _ _ _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    unfold site
    congr 1
    rw [pow_succ]
    ring

variable [IsProbabilityMeasure μ]

theorem integrable_site (μ : Measure ℝ) [IsProbabilityMeasure μ] (P Q i j : ℕ) :
    Integrable (site P Q i j) μ := by
  apply Integrable.of_bound (measurable_site P Q i j).aestronglyMeasurable (1/4)
  apply Filter.Eventually.of_forall
  intro x
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ site P Q i j x from sq_nonneg _)]
  exact sqDist_le _

def siteCost (P a : ℕ) (q : ℕ × ℕ) (x : ℝ) : ℝ :=
  3 * ((a : ℝ)^2 * site P (a*P+1) (q.1+1) q.2 x +
    site P (a*P+1) q.1 q.2 x + site P (a*P+1) q.1 (q.2+1) x)

theorem int_size (n : ℤ) : (n.natAbs : ℝ) ≤ (n : ℝ)^2 := by
  have h : |(n : ℝ)| ≤ (n : ℝ)^2 := by
    by_cases hn : n = 0
    · simp [hn]
    · have h₁ : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      nlinarith [sq_abs (n : ℝ)]
  simpa using h

theorem cost_bound (P a : ℕ) (q : ℕ × ℕ) (x : ℝ) :
    ((carry P a x q).natAbs : ℝ) ≤ siteCost P a q x := by
  obtain ⟨i,j⟩ := q
  refine (int_size _).trans ?_
  rw [carry_identity]
  simp only [siteCost, ← site_sq]
  have h : ∀ u v w : ℝ, (u-(v+w))^2 ≤ 3*(u^2+v^2+w^2) := by
    intro u v w
    nlinarith [sq_nonneg (u+v), sq_nonneg (u+w), sq_nonneg (v-w)]
  rw [← mul_pow]
  exact h _ _ _

theorem integrable_cost (μ : Measure ℝ) [IsProbabilityMeasure μ] (P a : ℕ) (q : ℕ × ℕ) :
    Integrable (siteCost P a q) μ :=
  ((((integrable_site μ _ _ _ _).const_mul _).add (integrable_site μ _ _ _ _)).add
    (integrable_site μ _ _ _ _)).const_mul _

theorem integral_cost (ha : 2 ≤ a) (hP : Invariant μ P) (hQ : Invariant μ (a*P+1))
    (q : ℕ × ℕ) : (∫ x, siteCost P a q x ∂μ) ≤ 5*((a : ℝ)^2 * energy μ) := by
  have h₁ := (integrable_site μ P (a*P+1) (q.1+1) q.2).const_mul ((a : ℝ)^2)
  have h₂ := integrable_site μ P (a*P+1) q.1 q.2
  have h₃ := integrable_site μ P (a*P+1) q.1 (q.2+1)
  have h₁₂ : Integrable (fun x => (a : ℝ)^2 * site P (a*P+1) (q.1+1) q.2 x +
      site P (a*P+1) q.1 q.2 x) μ := h₁.add h₂
  unfold siteCost
  rw [integral_const_mul, integral_add h₁₂ h₃,
    integral_add h₁ h₂,
    integral_const_mul, integral_site hP hQ, integral_site hP hQ, integral_site hP hQ]
  have h : 2 ≤ (a : ℝ) := by exact_mod_cast ha
  have hs : 3 * ((a : ℝ)^2 + 1 + 1) ≤ 5*(a : ℝ)^2 := by nlinarith
  linarith [mul_le_mul_of_nonneg_right hs (energy_nonneg μ)]

end
end FibreEntropy
