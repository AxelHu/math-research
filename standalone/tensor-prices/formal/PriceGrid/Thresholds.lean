module

public import PriceGrid.Main
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Integration of cut profiles along a fixed projection

The jump at a letter value is the difference of the innovations for
the two orders. Subtracting the same step at zero makes each summand
integrable separately. The answer accommodates arbitrary ties.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Grid
open scoped Classical
open Real MeasureTheory

private def step (v t : ℝ) := (if t < v then (1 : ℝ) else 0) - if t < 0 then 1 else 0

private theorem step_data (v : ℝ) :
    Integrable (step v) ∧ (∫ t, step v t) = v := by
  have hi (a b : ℝ) : Integrable ((Set.Ico a b).indicator (1 : ℝ → ℝ)) :=
    (integrable_indicator_iff measurableSet_Ico).mpr
      (integrableOn_const (measure_Ico_lt_top.ne) : IntegrableOn (fun _ => (1 : ℝ)) _ _)
  rcases le_total 0 v with h|h
  · have he : step v = (Set.Ico 0 v).indicator 1 := by
      funext t
      by_cases ht : t < 0
      · simp [step, ht, ht.trans_le h, Set.indicator, ht.not_ge]
      simp [step, Set.indicator, ht, le_of_not_gt ht]
    rw [he, integral_indicator_one measurableSet_Ico, Real.volume_real_Ico, sub_zero, max_eq_left h]
    exact ⟨hi _ _, rfl⟩
  · have he : step v = fun t => -(Set.Ico v 0).indicator 1 t := by
      funext t
      by_cases ht : t < v
      · simp [step, ht, ht.trans_le h, Set.indicator, ht.not_ge]
      simp [step, Set.indicator, ht, le_of_not_gt ht]
    rw [he, integral_neg, integral_indicator_one measurableSet_Ico, Real.volume_real_Ico,
      max_eq_left (sub_nonneg.mpr h), zero_sub, neg_neg]
    exact ⟨(hi _ _).neg,rfl⟩

variable {I : Type} [Fintype I] {G : I → Type} [∀ i, AddCommGroup (G i)]
variable [∀ i, Fintype (G i)] (F : ∀ i, Factors (G i)) (C : AddSubgroup ((i : I) → G i))
variable (w : I → ℝ)

def profile (t : ℝ) := cut C (fun i => t < w i)

private def jump (j : Fine F) :=
  gain (splitCode F C) (order (lifted F w)) j - gain (splitCode F C) (-order (lifted F w)) j

omit [∀ i, Fintype (G i)] in
private theorem jump_total : ∑ j, jump F C w j = 0 := by
  let v := lifted F w
  unfold jump
  rw [Finset.sum_sub_distrib, sum_gain _ _ (ports F) (order_injective v),
    sum_gain _ _ (ports F) (injective_neg _ (order_injective v)), sub_self]

private theorem profile_eq :
    profile C w = fun t => ∑ j, step (lifted F w j) t * jump F C w j := by
  funext t
  let v := lifted F w
  let s := fun j => t < v j
  have hs (i j) (hi : s i) (hij : order v i < order v j) : s j :=
    lt_of_lt_of_le hi (order_refines v hij)
  rw [profile, ← cut_split F C]
  change cut (splitCode F C) s = _
  rw [cut_eq _ (order v) (ports F) (order_injective v) s hs]
  have he : ∑ j : Subtype s, jump F C w j.val =
      ∑ j, if s j then jump F C w j else 0 := by
    rw [← Fintype.sum_subtype_add_sum_subtype s (fun j => if s j then jump F C w j else 0)]
    have ht : ∀ j : Subtype s, s j.val := fun j => j.property
    have hn : ∀ j : {j // ¬s j}, ¬s j.val := fun j => j.property
    simp only [ht,hn,ite_true,ite_false,Finset.sum_const_zero,add_zero]
  refine he.trans ?_
  unfold step
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, jump_total, mul_zero, sub_zero]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : s j <;> simp [← show s j = (t < lifted F w j) from rfl,hj]

theorem profile_integrable : Integrable (profile C w) := by
  rw [profile_eq (decompose G)]
  exact integrable_finsetSum _ fun _ _ => (step_data _).1.mul_const _

theorem integral_profile :
    (∫ t, profile C w t) = directionMoment C w + directionMoment C (-w) := by
  let F := decompose G
  let v := lifted F w
  rw [profile_eq F, integral_finsetSum _ (fun _ _ => (step_data _).1.mul_const _)]
  rw [directionMoment_eq F C w (order v) (order_injective _) (fun _ _ h => order_refines v h),
    directionMoment_eq F C (-w) (-order v) (injective_neg _ (order_injective _))
      (fun _ _ h => neg_le_neg (order_refines v (neg_lt_neg_iff.mp h)))]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_mul_const, (step_data _).2]
  simp [jump, v, lifted, mul_add, sub_eq_add_neg]

end PhasePrices.Grid
