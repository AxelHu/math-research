import ConditionalPowers.OriginalReturnFamilies

/-! Positive probabilities on a disjoint union of a fixed auxiliary
alphabet and arbitrarily many sample labels. Distinct labels are kept
even if two selected similarity words happen to be equal. -/

noncomputable section
open Set Real MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace ConditionalPowers.OriginalReturnWeights

def tags (n m : ℕ) : Fin (n+1) ⊕ Fin m ≃ Fin (n+m+1) :=
  finSumFinEquiv.trans (finCongr (by omega))

def weight (n : ℕ) {m : ℕ} (p : Fin m → ℝ) (t : ℝ) : Fin (n+1) ⊕ Fin m → ℝ :=
  Sum.elim (fun _ => (1/t)/(n+1)) (fun b => (1-1/t)*p b)

variable (n : ℕ) {m : ℕ} {p : Fin m → ℝ} {t : ℝ}

theorem weight_pos (ht : 1 < t) (hp : ∀ b, 0 < p b) :
    ∀ a, 0 < weight n p t a := by
  have pos : 0 < t := zero_lt_one.trans ht
  rintro (a|b)
  · change 0 < (1/t)/((n : ℝ)+1)
    positivity
  · exact mul_pos (sub_pos.mpr ((div_lt_one pos).mpr ht)) (hp b)

theorem weight_sum (hs : ∑ b, p b = 1) : ∑ a, weight n p t a = 1 := by
  rw [Fintype.sum_sum_type]
  change (∑ _ : Fin (n+1), (1/t)/((n : ℝ)+1)) +
    (∑ b, (1-1/t)*p b) = 1
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one,←Finset.mul_sum,hs,mul_one,mul_div_cancel₀ _ (by positivity)]
  ring

theorem distribution (ht : 1 < t) (hp : ∀ b, 0 < p b) (hs : ∑ b, p b = 1) :
    ∃ q : Measure (Fin (n+m+1)), IsProbabilityMeasure q ∧ (∀ a, 0 < q {a}) ∧
      ∀ a, q {tags n m a} = ENNReal.ofReal (weight n p t a) := by
  let r : Fin (n+m+1) → ℝ := fun a => weight n p t ((tags n m).symm a)
  have hr (a) : 0 < r a := weight_pos n ht hp _
  have sum : ∑ a, r a = 1 :=
    ((tags n m).symm.sum_comp (weight n p t)).trans (weight_sum n hs)
  have total : ∑ a, ENNReal.ofReal (r a) = 1 := by
    rw [←ENNReal.ofReal_sum_of_nonneg (fun a _ => (hr a).le),sum,ENNReal.ofReal_one]
  let μ := PMF.ofFintype (fun a => ENNReal.ofReal (r a)) total
  have mass (a) : μ.toMeasure {a} = ENNReal.ofReal (r a) :=
    μ.toMeasure_apply_singleton a (measurableSet_singleton _)
  refine ⟨μ.toMeasure,inferInstance,fun a => ?_,fun a => ?_⟩
  · rw [mass]
    exact ENNReal.ofReal_pos.mpr (hr a)
  · rw [mass]
    simp [r]

end ConditionalPowers.OriginalReturnWeights
