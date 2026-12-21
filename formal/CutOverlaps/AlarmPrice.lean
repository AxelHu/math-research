import CutOverlaps.ReverseUnion

/-!
# Prediction with any number of hidden future centers

One alarm is enough to control every entry of a probability row.
Its price is predictable, and its common upper bound need not be.
-/

noncomputable section
open MeasureTheory Finset
namespace CutOverlaps

variable {Ω α : Type*} {m e m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g Z : Ω → ℝ}

lemma posterior_deviation (hme : m ≤ e) (he : e ≤ m₀)
    (mg : Measurable[m] g) (ig : Integrable g μ) (iz : Integrable Z μ)
    (bound : ∀ x, |μ[f | e] x - g x| ≤ Z x) :
    ∀ᵐ x ∂μ, |μ[f | m] x - g x| ≤ μ[Z | m] x := by
  let D := μ[f | e] - g
  have dint : Integrable D μ := integrable_condExp.sub ig
  have high : D ≤ᵐ[μ] Z := Filter.Eventually.of_forall fun x =>
    (le_abs_self _).trans (bound x)
  have low : -D ≤ᵐ[μ] Z := Filter.Eventually.of_forall fun x =>
    (neg_le_abs _).trans (bound x)
  have eq : μ[D | m] =ᵐ[μ] μ[f | m] - g := by
    refine (condExp_sub integrable_condExp ig m).trans ?_
    rw [condExp_of_stronglyMeasurable (hme.trans he) mg.stronglyMeasurable ig]
    exact (condExp_condExp_of_le hme he).sub (Filter.EventuallyEq.refl _ _)
  filter_upwards [eq,condExp_mono (m := m) dint iz high,
    condExp_mono (m := m) dint.neg iz low,condExp_neg (μ := μ) D m] with x hx a b es
  rw [es,Pi.neg_apply,hx,Pi.sub_apply] at b
  rw [hx,Pi.sub_apply] at a
  exact abs_le.mpr ⟨neg_le.mp b,a⟩

def toll (l K u : ℝ) (A : Set Ω) (x : Ω) := l+K*(u+bit A x)

lemma toll_seen {A : Set Ω} (ha : MeasurableSet[m] A) (l K u : ℝ) :
    Measurable[m] (toll l K u A) :=
  measurable_const.add (measurable_const.mul (measurable_const.add (bit_measurable ha)))

lemma toll_nonneg {l K u : ℝ} (hl : 0 < l) (hk : 0 ≤ K) (hu : 0 < u) (A : Set Ω) (x : Ω) :
    0 ≤ toll l K u A x :=
  add_nonneg hl.le (mul_nonneg hk (add_nonneg hu.le (bit_nonneg _ _)))

lemma toll_le {A B : Set Ω} {K : ℝ} (hk : 0 ≤ K) (ab : A ⊆ B) (l u : ℝ) :
    toll l K u A ≤ toll l K u B := by
  intro x
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hk)
  by_cases hx : x ∈ A
  · simp [bit,hx,ab hx]
  · simpa [bit,hx] using bit_nonneg B x

lemma toll_integrable {A : Set Ω} (ha : MeasurableSet A) (l K u : ℝ) :
    Integrable (toll l K u A) μ :=
  (integrable_const _).add (((integrable_const _).add (bit_integrable μ ha)).const_mul _)

lemma toll_mean {A : Set Ω} (ha : MeasurableSet A) (l K u : ℝ) :
    (∫ x, toll l K u A x ∂μ) = l+K*(u+μ.real A) := by
  have hi := bit_integrable μ ha
  have is : Integrable (fun x => u + bit A x) μ := (integrable_const _).add hi
  unfold toll
  rw [integral_add (integrable_const l) (is.const_mul K),
    integral_const_mul,integral_add (integrable_const _) hi,bit_mean μ ha,
    integral_const,integral_const,probReal_univ,one_smul,one_smul]

variable [Fintype α] {X : Ω → α} {v : α → Ω → ℝ}
    {M : ℕ → MeasurableSpace Ω} {q : α → ℝ}

def alarmResidual (μ : Measure Ω) (e : MeasurableSpace Ω) (X : Ω → α)
    (v : α → Ω → ℝ) (x : Ω) := ∑ a, |μ[letter X a | e] x - v a x|

omit [IsProbabilityMeasure μ] in
lemma residual_data (iv : ∀ a, Integrable (v a) μ) :
    Integrable (alarmResidual μ e X v) μ ∧ (∀ x, 0 ≤ alarmResidual μ e X v x) ∧
      (∫ x, alarmResidual μ e X v x ∂μ) = totalError μ e X v := by
  have ok : ∀ a ∈ univ, Integrable (fun x => |μ[letter X a | e] x - v a x|) μ :=
    fun a _ => (integrable_condExp.sub (iv a)).abs
  exact ⟨integrable_finset_sum _ ok,fun _ => sum_nonneg fun _ _ => abs_nonneg _,
    integral_finset_sum _ ok⟩

lemma posterior_blend (hr : ∀ x, IsRow (fun a => v a x))
    (iv : ∀ a, Integrable (v a) μ) (hx : ∀ a, MeasurableSet {x | X x = a})
    (hq : IsRow q) {l K u : ℝ} (hl : 0 < l) (hk : 0 ≤ K) (hu : 0 < u)
    (large : ∀ a, 1+l ≤ K*(l*q a)) (he : e ≤ m₀)
    (j : ℕ) (hj : M j ≤ e) (mv : ∀ a, Measurable[M j] (v a)) (a : α) :
    ∀ᵐ x ∂μ, μ[letter X a | M j] x ≤
      Real.exp (toll l K u (alarm μ M (alarmResidual μ e X v) u j) x) * blend l (q a) (v a x) := by
  let Z := alarmResidual μ e X v
  let A := alarm μ M Z u j
  have high (x : Ω) : |μ[letter X a | e] x - v a x| ≤ Z x :=
    single_le_sum (f := fun b => |μ[letter X b | e] x - v b x|)
      (fun _ _ => abs_nonneg _) (mem_univ a)
  filter_upwards [actual_row (μ := μ) (hj.trans he) hx,
    posterior_deviation hj he (mv a) (iv a) (residual_data iv).1 high] with x row err
  refine blend_estimate hl (hq.1 a) ((hr x).1 a) hk (large a) ?_
  change |μ[letter X a | M j] x - v a x| ≤ u+bit A x
  by_cases alarmed : x ∈ A
  · rw [show bit A x = 1 by simp [bit,alarmed]]
    have upper : μ[letter X a | M j] x ≤ 1 := row.le a
    have lower : 0 ≤ μ[letter X a | M j] x := row.1 a
    have base : v a x ≤ 1 := (hr x).le a
    have sign : 0 ≤ v a x := (hr x).1 a
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  · exact err.trans ((not_lt.mp alarmed).trans (le_add_of_nonneg_right (bit_nonneg _ _)))

end CutOverlaps
