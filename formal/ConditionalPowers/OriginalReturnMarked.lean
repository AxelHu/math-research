import ConditionalPowers.OriginalReturnEntropyStep
import ConditionalPowers.OriginalReturnWeights

/-! A single extra label suffices to record all auxiliary letters.
The ordinary sample entropy retains a factor of at least 1 - 1/t. -/

noncomputable section
open Set MeasureTheory Real
namespace ConditionalPowers.OriginalReturnInformation
open EntropyObservations EntropyFromLabels MeasureLabelEntropy OriginalReturnWeights
variable {I J : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [Fintype J] [DecidableEq J]

omit [Fintype J] in
theorem count_mass (q : Measure I) [IsFiniteMeasure q] (f : I → J) (j : J) :
    labelProbability q f j = labelMass (fun a => q.real {a}) f j := by
  classical
  have h : MeasurableSet (f ⁻¹' {j}) := (Set.toFinite _).measurableSet
  rw [labelProbability,←sum_measured_fibers q id measurable_id _ h,labelMass]
  apply Finset.sum_congr rfl
  intro a _
  by_cases e : f a = j
  · have sub : {a} ⊆ f ⁻¹' {j} := singleton_subset_iff.mpr e
    rw [Set.preimage_id,inter_eq_self_of_subset_right sub,if_pos e]
  · have empty : (f ⁻¹' {j}) ∩ {a} = ∅ := by
      ext x
      simp only [mem_inter_iff,mem_preimage,mem_singleton_iff,notMem_empty,iff_false]
      rintro ⟨h,rfl⟩
      exact e h
    rw [Set.preimage_id,empty,if_neg e,measureReal_empty]

theorem scale_sh {r x : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hx : 0 ≤ x) :
    r * sh x ≤ sh (r*x) := by
  by_cases hz : x = 0
  · simp [hz,sh]
  rw [sh,sh,log_mul hr.ne' hz]
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hr.le hx)
    (log_nonpos hr.le hr')]

variable {m : ℕ} (n : ℕ)

def mark (f : Fin m → J) : Fin (n+m+1) → Unit ⊕ J :=
  Sum.elim (fun _ => Sum.inl ()) (fun b => Sum.inr (f b)) ∘ (tags n m).symm

omit [Fintype J] [DecidableEq J] in
@[simp] theorem mark_left (f : Fin m → J) (a : Fin (n+1)) :
    mark n f (tags n m (.inl a)) = .inl () := by simp [mark]

omit [Fintype J] [DecidableEq J] in
@[simp] theorem mark_right (f : Fin m → J) (b : Fin m) :
    mark n f (tags n m (.inr b)) = .inr (f b) := by simp [mark]

omit [Fintype J] in
theorem ordinary_mass (q : Measure (Fin (n+m+1))) [IsProbabilityMeasure q]
    (f : Fin m → J) {p : Fin m → ℝ} {t : ℝ} (ht : 1 < t) (hp : ∀ b, 0 < p b)
    (hm : ∀ b, q {tags n m (.inr b)} = ENNReal.ofReal ((1-1/t)*p b)) (j : J) :
    labelProbability q (mark n f) (.inr j) = (1-1/t)*labelMass p f j := by
  rw [count_mass,labelMass,←(tags n m).sum_comp,Fintype.sum_sum_type]
  simp only [mark_left,mark_right,reduceCtorEq,if_false,Finset.sum_const_zero,zero_add,
    Sum.inr.injEq,Measure.real,hm]
  rw [labelMass,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [ENNReal.toReal_ofReal (mul_nonneg
    (sub_nonneg.mpr ((div_le_one (zero_lt_one.trans ht)).mpr ht.le)) (hp b).le)]
  split <;> simp

theorem marked_entropy (q : Measure (Fin (n+m+1))) [IsProbabilityMeasure q]
    (f : Fin m → J) {p : Fin m → ℝ} {t : ℝ} (ht : 1 < t) (hp : ∀ b, 0 < p b)
    (hm : ∀ b, q {tags n m (.inr b)} = ENNReal.ofReal ((1-1/t)*p b)) :
    (1-1/t) * (∑ j, sh (labelMass p f j)) ≤ entropy q (mark n f) := by
  have hp' := zero_lt_one.trans ht
  rw [entropy,Fintype.sum_sum_type,Finset.mul_sum]
  apply le_add_of_nonneg_of_le
  · exact Finset.sum_nonneg fun _ _ => sh_nonneg _ measureReal_nonneg measureReal_le_one
  apply Finset.sum_le_sum
  intro j _
  rw [ordinary_mass n q f ht hp hm]
  apply scale_sh (sub_pos.mpr ((div_lt_one hp').mpr ht)) (by linarith [one_div_pos.mpr hp'])
  exact Finset.sum_nonneg fun _ _ => by split <;> simp [(hp _).le]

end ConditionalPowers.OriginalReturnInformation
