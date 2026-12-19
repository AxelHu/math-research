import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith

/-! The high moment step in Proposition 2.1. The parameter measure
need not be normalized and the choice of a witness can vary by word. -/
namespace MovingExceptions
open MeasureTheory Finset
open scoped ENNReal

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]

theorem subprobability_power (hμ : μ.real Set.univ ≤ 1) {d : ℕ} (hd : 0 < d)
    (f : α → ℝ) (hn : ∀ x, 0 ≤ f x) (hi : Integrable f μ)
    (hp : Integrable (fun x => f x ^ d) μ) :
    (∫ x, f x ∂μ) ^ d ≤ ∫ x, f x ^ d ∂μ := by
  by_cases hm : μ = 0
  · simp [hm,zero_pow hd.ne']
  haveI : NeZero μ := ⟨hm⟩
  have hpos : 0 < μ.real Set.univ := measureReal_univ_pos
  have hh := (convexOn_pow (𝕜 := ℝ) d).map_average_le
    (continuous_id.pow d).continuousOn isClosed_Ici (ae_of_all μ hn) hi hp
  simp only [average_eq,smul_eq_mul,inv_mul_eq_div,div_pow] at hh
  have hle := (div_le_iff₀ (pow_pos hpos d)).mp hh
  have hn' : 0 ≤ ∫ x, f x ^ d ∂μ := integral_nonneg fun x => pow_nonneg (hn x) _
  refine hle.trans ?_
  apply (mul_le_mul_of_nonneg_left (pow_le_of_le_one hpos.le hμ hd.ne')
    (div_nonneg hn' hpos.le)).trans
  rw [div_mul_cancel₀ _ hpos.ne']

variable [Fintype ι]

theorem incidence_integral (w : ι → ℝ) (E : ι → Set α) (he : ∀ i, MeasurableSet (E i)) :
    Integrable (fun x => ∑ i, (E i).indicator (fun _ => w i) x) μ ∧
    (∫ x, ∑ i, (E i).indicator (fun _ => w i) x ∂μ) = ∑ i, w i * μ.real (E i) := by
  have hi (i : ι) (_ : i ∈ univ) :
      Integrable ((E i).indicator (fun _ => w i)) μ :=
    (integrable_const _).indicator (he i)
  refine ⟨integrable_finset_sum _ hi,?_⟩
  rw [integral_finset_sum _ hi]
  apply sum_congr rfl
  intro i _
  rw [integral_indicator_const _ (he i),smul_eq_mul,mul_comm]

omit [MeasurableSpace α] in
theorem incidence_power (w : ι → ℝ) (E : ι → Set α) (d : ℕ) (x : α) :
    (∑ i, (E i).indicator (fun _ => w i) x) ^ d =
      ∑ t : Fin d → ι, (⋂ i, E (t i)).indicator (fun _ => ∏ i, w (t i)) x := by
  classical
  rw [Fintype.sum_pow]
  apply sum_congr rfl
  intro t _
  simp only [Set.indicator_apply,prod_ite_zero,mem_univ,true_implies,Set.mem_iInter]

/-- The weight of all good tuples is at most one. The average excess
over their common intersection bound accounts for all rejected tuples. -/
theorem incidence_moment (hμ : μ.real Set.univ ≤ 1) {d : ℕ} (hd : 0 < d)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i ≤ 1)
    (E : ι → Set α) (he : ∀ i, MeasurableSet (E i))
    {a δ ε : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) (thick : ∀ i, a ≤ μ.real (E i))
    (excess : (Fin d → ι) → ℝ)
    (joint : ∀ t : Fin d → ι, μ.real (⋂ i, E (t i)) ≤ δ + excess t)
    (rare : ∑ t : Fin d → ι, (∏ i, w (t i)) * excess t ≤ ε) :
    (a * ∑ i, w i) ^ d ≤ δ + ε := by
  classical
  let f (x) := ∑ i, (E i).indicator (fun _ => w i) x
  let W (t : Fin d → ι) := ∏ i, w (t i)
  let S (t : Fin d → ι) := ⋂ i, E (t i)
  have hi := incidence_integral (μ := μ) w E he
  have hj := incidence_integral (μ := μ) W S (fun t => MeasurableSet.iInter fun i => he (t i))
  have eq : (fun x => f x ^ d) =
      fun x => ∑ t : Fin d → ι, (S t).indicator (fun _ => W t) x :=
    funext (incidence_power w E d)
  have hn (x) : 0 ≤ f x := by
    exact sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => hw i) x
  have htotal : ∑ t, W t ≤ 1 := by
    unfold W
    rw [← Fintype.sum_pow]
    exact pow_le_one₀ (sum_nonneg fun i _ => hw i) hs
  have hmean : a * ∑ i, w i ≤ ∫ x, f x ∂μ := by
    unfold f
    rw [hi.2,mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (thick i) (hw i)
  have hpow := subprobability_power hμ hd f hn hi.1 (eq.symm ▸ hj.1)
  have hep : (∫ x, f x ^ d ∂μ) = ∑ t, W t * μ.real (S t) := by
    exact (congrArg (fun g : α → ℝ => ∫ x, g x ∂μ) eq).trans hj.2
  refine (pow_le_pow_left₀ (mul_nonneg ha (sum_nonneg fun i _ => hw i)) hmean d).trans
    (hpow.trans ?_)
  rw [hep]
  calc
    _ ≤ ∑ t, W t * (δ + excess t) := by
      exact sum_le_sum fun t _ => mul_le_mul_of_nonneg_left (joint t)
        (prod_nonneg fun i _ => hw (t i))
    _ = (∑ t, W t) * δ + ∑ t, W t * excess t := by
      simp only [mul_add,sum_add_distrib,sum_mul]
    _ ≤ δ + ε := add_le_add (mul_le_of_le_one_left hδ htotal) rare

end MovingExceptions
