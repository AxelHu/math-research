import CutOverlaps.SlotTests

/-!
# One exceptional set for all finite future horizons

The reveal history at one fixed site decreases with the number of
remaining hidden sites. In a finite union we charge its last crossing,
which is measurable in the history of that crossing.
-/

noncomputable section
open MeasureTheory Set
open scoped ENNReal
namespace CutOverlaps

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {M : ℕ → MeasurableSpace Ω}
    {A : ℕ → Set Ω} {Z : Ω → ℝ} {u : ℝ}

theorem reverse_union (sub : ∀ i, M i ≤ m₀) (down : Antitone M)
    (events : ∀ i, MeasurableSet[M i] (A i))
    (hi : Integrable Z μ) (nn : ∀ x, 0 ≤ Z x) (hu : 0 < u)
    (pay : ∀ i (D : Set Ω), MeasurableSet[M i] D → D ⊆ A i →
      μ.real D * u ≤ ∫ x in D, Z x ∂μ) :
    μ.real (⋃ i, A i) ≤ (∫ x, Z x ∂μ) / u := by
  let U (n : ℕ) := {x | ∃ i < n, x ∈ A i}
  have mono : Monotone U := by
    rintro n m h x ⟨i,hin,hx⟩
    exact ⟨i,lt_of_lt_of_le hin h,hx⟩
  have fin (n : ℕ) (D : Set Ω) (md : MeasurableSet[M n] D) :
      μ.real (D ∩ U n) * u ≤ ∫ x in D, Z x ∂μ := by
    induction n generalizing D with
    | zero =>
      rw [show U 0 = ∅ by simp [U],inter_empty,measureReal_empty,zero_mul]
      exact setIntegral_nonneg (sub 0 _ md) (fun x _ => nn x)
    | succ n ih =>
      have md' := down (Nat.le_succ n) _ md
      have seen := sub n _ (md'.inter (events n))
      have split : D ∩ U (n+1) ⊆ (D \ A n) ∩ U n ∪ D ∩ A n := by
        rintro x ⟨xd,i,hi',xi⟩
        by_cases inside : x ∈ A n
        · exact Or.inr ⟨xd,inside⟩
        · refine Or.inl ⟨⟨xd,inside⟩,i,?_,xi⟩
          exact lt_of_le_of_ne (Nat.le_of_lt_succ hi') (fun h => inside (h ▸ xi))
      have dj : Disjoint (D \ A n) (D ∩ A n) :=
        disjoint_left.mpr fun _ hx hy => hx.2 hy.2
      have eq := setIntegral_union dj seen hi.integrableOn hi.integrableOn
      rw [diff_union_inter] at eq
      refine (mul_le_mul_of_nonneg_right (measureReal_mono split) hu.le).trans ?_
      rw [measureReal_union (dj.mono_left inter_subset_left) seen,add_mul,eq]
      exact add_le_add (ih _ (md'.diff (events n)))
        (pay n _ (md'.inter (events n)) inter_subset_right)
  have all : (⋃ i, A i) = ⋃ n, U n := by
    ext x
    simp only [mem_iUnion,U,mem_setOf_eq]
    exact ⟨fun ⟨i,h⟩ => ⟨i+1,i,lt_add_one i,h⟩,fun ⟨_,i,_,h⟩ => ⟨i,h⟩⟩
  have upper : μ (⋃ i, A i) ≤ ENNReal.ofReal ((∫ x, Z x ∂μ) / u) := by
    rw [all,mono.measure_iUnion]
    refine iSup_le fun n => ?_
    have b := fin n univ MeasurableSet.univ
    rw [univ_inter,setIntegral_univ] at b
    have d := ENNReal.ofReal_le_ofReal ((le_div_iff₀ hu).mpr b)
    rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top _ _)] at d
  have low := ENNReal.toReal_mono ENNReal.ofReal_ne_top upper
  rwa [ENNReal.toReal_ofReal (div_nonneg (integral_nonneg nn) hu.le)] at low

def alarm (μ : Measure Ω) (M : ℕ → MeasurableSpace Ω) (Z : Ω → ℝ) (u : ℝ) (i : ℕ) :=
  {x | u < μ[Z | M i] x}

omit [IsProbabilityMeasure μ] in
lemma alarm_seen (i : ℕ) : MeasurableSet[M i] (alarm μ M Z u i) :=
  measurableSet_lt measurable_const stronglyMeasurable_condExp.measurable

theorem alarm_tail (sub : ∀ i, M i ≤ m₀) (down : Antitone M)
    (hi : Integrable Z μ) (nn : ∀ x, 0 ≤ Z x) (hu : 0 < u) :
    μ.real (⋃ i, alarm μ M Z u i) ≤ (∫ x, Z x ∂μ) / u := by
  refine reverse_union sub down alarm_seen hi nn hu ?_
  intro i D md inside
  have ineq := setIntegral_mono_on (integrable_const u).integrableOn
    (integrable_condExp (μ := μ) (f := Z) (m := M i)).integrableOn (sub i _ md)
    (fun x hx => le_of_lt (inside hx))
  rwa [setIntegral_const,smul_eq_mul,setIntegral_condExp (sub i) hi md] at ineq

end CutOverlaps
