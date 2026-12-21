import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# A generation of finite independent families

Fix a realized history. There can be any finite number of parents.
The variable Y_i is the entire contribution of parent i, so we ask
for pairwise independence between parents only.
-/

namespace CriticalAbsorption

open MeasureTheory ProbabilityTheory Filter Set Finset

noncomputable section

variable {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ}

/-- The paper bounds a child's weight after multiplication by the
size of its sibling family. The empty family costs zero. -/
theorem family_cap {a : ℝ} (ha : 0 ≤ a) {d : ℕ} (X : Fin d → ℝ)
    (h : ∀ i, d * X i ≤ a) : ∑ i, X i ≤ a := by
  by_cases hd : d = 0
  · subst d
    simpa using ha
  have hd' : 0 < (d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hd
  apply le_of_mul_le_mul_left _ hd'
  rw [Finset.mul_sum]
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ ↦ h i)

/-- A finite representation need only exist for each typical history.
The number of parents can vary without a deterministic bound. -/
def FamilyLaw (ν : Measure Ξ) (X : Ξ → ℝ) (w a : ℝ) : Prop :=
  ∃ (m : ℕ) (Y : Fin m → Ξ → ℝ),
    (∀ i, Measurable (Y i)) ∧
    (∀ i, ∀ᵐ z ∂ν, Y i z ∈ Icc (0:ℝ) a) ∧
    (∀ i j, i ≠ j → IndepFun (Y i) (Y j) ν) ∧
    X =ᵐ[ν] (fun z ↦ ∑ i, Y i z) ∧
    (∑ i, ∫ z, Y i z ∂ν) = w

variable [IsProbabilityMeasure ν]

theorem FamilyLaw.moments {X : Ξ → ℝ} {w a : ℝ} (h : FamilyLaw ν X w a) :
    Integrable X ν ∧ (∫ z, X z ∂ν) = w ∧
    Integrable (fun z ↦ X z ^ 2) ν ∧ (∫ z, X z ^ 2 ∂ν) ≤ w^2 + a*w := by
  obtain ⟨m,Y,hm,hb,hi,he,hw⟩ := h
  let q := fun i ↦ ∫ z, Y i z ∂ν
  have hy (i : Fin m) : Integrable (Y i) ν := by
    apply (integrable_const a).mono' (hm i).aestronglyMeasurable
    filter_upwards [hb i] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg hz.1]
    exact hz.2
  have hp (i j : Fin m) : Integrable (fun z ↦ Y i z * Y j z) ν := by
    apply (integrable_const (a*a)).mono' ((hm i).mul (hm j)).aestronglyMeasurable
    filter_upwards [hb i,hb j] with z hu hv
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hu.1 hv.1)]
    exact mul_le_mul hu.2 hv.2 hv.1 (hu.1.trans hu.2)
  have hcost (i j : Fin m) : (∫ z, Y i z * Y j z ∂ν) ≤
      q i * q j + if i = j then a * q j else 0 := by
    by_cases hij : i = j
    · subst j
      rw [if_pos rfl]
      apply le_add_of_nonneg_of_le (mul_self_nonneg _)
      change _ ≤ a * ∫ z, Y i z ∂ν
      rw [← integral_const_mul]
      apply integral_mono_ae (hp i i) ((hy i).const_mul a)
      filter_upwards [hb i] with z hz using mul_le_mul_of_nonneg_right hz.2 hz.1
    · rw [if_neg hij,add_zero]
      exact le_of_eq ((hi i j hij).integral_mul_eq_mul_integral
        (hm i).aestronglyMeasurable (hm j).aestronglyMeasurable)
  have hs : (fun z ↦ X z^2) =ᵐ[ν]
      (fun z ↦ ∑ i, ∑ j, Y i z * Y j z) := by
    filter_upwards [he] with z hz
    rw [hz, sq, Finset.sum_mul_sum]
  have hi' (i : Fin m) : Integrable (fun z ↦ ∑ j, Y i z * Y j z) ν :=
    integrable_finset_sum _ (fun j _ ↦ hp i j)
  refine ⟨(integrable_finset_sum _ (fun i _ ↦ hy i)).congr he.symm, ?_,
    (integrable_finset_sum _ (fun i _ ↦ hi' i)).congr hs.symm, ?_⟩
  · rw [integral_congr_ae he, integral_finset_sum _ (fun i _ ↦ hy i), hw]
  · rw [integral_congr_ae hs, integral_finset_sum _ (fun i _ ↦ hi' i)]
    calc
      _ ≤ ∑ i, ∑ j, (q i * q j + if i = j then a * q j else 0) := by
        apply Finset.sum_le_sum
        intro i _
        rw [integral_finset_sum _ (fun j _ ↦ hp i j)]
        exact Finset.sum_le_sum (fun j _ ↦ hcost i j)
      _ = w^2 + a*w := by
        simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,if_true]
        rw [← Finset.sum_mul_sum, ← Finset.mul_sum]
        change (∑ i, q i) * (∑ i, q i) + a * (∑ i, q i) = _
        rw [show (∑ i, q i) = w from hw,sq]

end

end CriticalAbsorption
