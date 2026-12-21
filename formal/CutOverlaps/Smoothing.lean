import CutOverlaps.ExteriorError

/-!
# Positive comparison rows

Adding a small multiple of the testing law gives a uniform floor.
A large floor is required only for rows seen at most sites.
-/

noncomputable section
open MeasureTheory Finset
namespace CutOverlaps

def blend (l q a : ℝ) := (a+l*q)/(1+l)

lemma blend_nn {l q a : ℝ} (hl : 0 < l) (hq : 0 ≤ q) (ha : 0 ≤ a) :
    0 ≤ blend l q a := by
  unfold blend
  positivity

lemma blend_floor {l q a δ : ℝ} (hl : 0 < l) (sl : l ≤ 1) (hq : 0 ≤ q)
    (hd : 0 ≤ δ) (ha : 2*δ*q ≤ a) : δ*q ≤ blend l q a := by
  rw [blend, le_div_iff₀ (by positivity : 0 < 1+l)]
  have cmp := mul_le_mul_of_nonneg_left sl (mul_nonneg hd hq)
  linarith [mul_nonneg hl.le hq]

lemma blend_estimate {l q a r D K : ℝ} (hl : 0 < l) (hq : 0 ≤ q) (ha : 0 ≤ a)
    (hk : 0 ≤ K) (large : 1+l ≤ K*(l*q)) (loss : |r-a| ≤ D) :
    r ≤ Real.exp (l+K*D) * blend l q a := by
  have dn := (abs_nonneg _).trans loss
  have bp := blend_nn hl hq ha
  have hK : 1 ≤ K * blend l q a := by
    rw [blend, ← mul_div_assoc, le_div_iff₀ (by positivity : 0 < 1+l),one_mul]
    exact large.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha) hk)
  have eq : (1+l) * blend l q a = a+l*q := by
    rw [blend, mul_div_cancel₀ _ (by positivity : 1+l ≠ 0)]
  calc
    r ≤ a+D := by linarith [(le_abs_self _).trans loss]
    _ ≤ (l+K*D+1)*blend l q a := by
      linarith [mul_le_mul_of_nonneg_left hK dn,mul_nonneg hl.le hq]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) bp

variable {α : Type*} [Fintype α]

lemma blend_sum {q a : α → ℝ} (hq : ∑ i, q i = 1)
    (ha : ∑ i, a i = 1) {l : ℝ} (hl : 0 < l) :
    ∑ i, blend l (q i) (a i) = 1 := by
  unfold blend
  rw [← sum_div,sum_add_distrib,← mul_sum,hq,ha,mul_one,div_self (by positivity)]

variable {Ω : Type*} {m e m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → α}

def letter (X : Ω → α) (a : α) : Ω → ℝ :=
  {z | X z = a}.indicator (fun _ => (1:ℝ))

def chargeRow (μ : Measure Ω) (m : MeasurableSpace Ω)
    (X : Ω → α) (u : α → Ω → ℝ) (l K : ℝ) (x : Ω) :=
  l+K*∑ a, |μ[letter X a | m] x - u a x|

def totalError (μ : Measure Ω) (e : MeasurableSpace Ω) (X : Ω → α)
    (u : α → Ω → ℝ) :=
  ∑ a, ∫ x, |μ[letter X a | e] x - u a x| ∂μ

lemma charge_properties {u : α → Ω → ℝ} (hme : m ≤ e) (he : e ≤ m₀)
    (hu : ∀ a, Measurable[m] (u a)) (iu : ∀ a, Integrable (u a) μ)
    {l K : ℝ} (hl : 0 < l) (hk : 0 ≤ K) :
    Measurable[m] (chargeRow μ m X u l K) ∧
    Integrable (chargeRow μ m X u l K) μ ∧
    (∀ x, 0 ≤ chargeRow μ m X u l K x) ∧
    (∫ x, chargeRow μ m X u l K x ∂μ) ≤ l+K*totalError μ e X u := by
  let D := fun a x => |μ[letter X a | m] x - u a x|
  have im : ∀ a ∈ univ, Integrable (D a) μ :=
    fun a _ => (integrable_condExp.sub (iu a)).abs
  have sm := integrable_finset_sum _ im
  refine ⟨measurable_const.add (measurable_const.mul (univ.measurable_fun_sum
    fun a _ => continuous_abs.measurable.comp (stronglyMeasurable_condExp.measurable.sub (hu a)))),
    (integrable_const l).add (sm.const_mul K),?_,?_⟩
  · intro x
    exact add_nonneg hl.le (mul_nonneg hk (sum_nonneg fun _ _ => abs_nonneg _))
  · unfold chargeRow
    rw [integral_add (integrable_const _) (sm.const_mul K),integral_const,
      probReal_univ,one_smul,integral_const_mul,integral_finset_sum _ im]
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (sum_le_sum ?_) hk)
    intro a _
    exact exterior_error hme he (hu a) (iu a)

end CutOverlaps
