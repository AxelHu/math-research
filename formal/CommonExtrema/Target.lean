import CommonExtrema.Allocation

/-!
# From all positive cutoffs to an equality of Borel measures

Intervals remain unnormalised. Their lengths are the product
probabilities of the matching cells. This avoids any hypothesis
on how an auxiliary conditional probability was chosen.
-/

open MeasureTheory CommonStates Set
open scoped ENNReal
noncomputable section

namespace CommonExtrema

def target (V p : ℝ) (u : ℝ) := p * (1 + Real.sqrt (V / u))

theorem target_measurable (V p : ℝ) : Measurable (target V p) :=
  measurable_const.mul (measurable_const.add (measurable_const.div measurable_id).sqrt)

theorem rank_tail {A B V t : ℝ} (ha : 0 ≤ A) (hab : A < B) (ht : 0 < t) :
    (volume.restrict (Ioo A B)).real {u | t < Real.sqrt (V/u)} =
      cap B V t - cap A V t := by
  have he : {u | t < Real.sqrt (V/u)} ∩ Ioo A B = Ioo A (min B (V/t^2)) := by
    ext u
    simp only [mem_inter_iff, mem_setOf_eq, mem_Ioo, lt_min_iff]
    constructor
    · rintro ⟨hu, hau, hub⟩
      refine ⟨hau, hub, ?_⟩
      rw [lt_div_iff₀ (sq_pos_of_pos ht), mul_comm]
      exact (lt_div_iff₀ (ha.trans_lt hau)).mp ((Real.lt_sqrt ht.le).mp hu)
    · rintro ⟨hau, hub, hu⟩
      refine ⟨(Real.lt_sqrt ht.le).mpr ?_, hau, hub⟩
      rw [lt_div_iff₀ (ha.trans_lt hau), mul_comm]
      exact (lt_div_iff₀ (sq_pos_of_pos ht)).mp hu
  rw [measureReal_restrict_apply' measurableSet_Ioo, he, Real.volume_real_Ioo, cap, cap]
  rcases le_total A (V/t^2) with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr (le_min hab.le h))]
  · rw [min_eq_right h, min_eq_right (h.trans hab.le), max_eq_right (sub_nonpos.mpr h), sub_self]

universe u v
variable {Ω : Type u} [MeasurableSpace Ω]

/-- The prescribed law as an exact family of tails or, equivalently, a
pushforward of length measure. -/
theorem allocation_iff {μ : Measure Ω} [IsFiniteMeasure μ] {h : Ω → ℝ}
    (hf : AEMeasurable h μ) {A B V p : ℝ} (ha : 0 ≤ A) (hab : A < B)
    (hv : 0 < V) (hp : 0 < p) (hm : μ.real univ = B-A) :
    μ.map (fun x => p * h x) = (volume.restrict (Ioo A B)).map (target V p) ↔
      ∀ t > 0, μ.real {x | t < h x - 1} = cap B V t - cap A V t := by
  let ν : Measure ℝ := volume.restrict (Ioo A B)
  haveI : IsFiniteMeasure ν := ⟨by
    unfold ν
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    exact ENNReal.ofReal_lt_top⟩
  have hν : ν.real univ = B-A := by
    rw [show ν = volume.restrict (Ioo A B) from rfl,
      measureReal_restrict_apply_univ, Real.volume_real_Ioo, max_eq_left (sub_nonneg.mpr hab.le)]
  have hf' : AEMeasurable (fun x => p*h x) μ := aemeasurable_const.mul hf
  have hu : (μ.map (fun x => p*h x)).real univ = (ν.map (target V p)).real univ := by
    rw [measureReal_def, measureReal_def, Measure.map_apply_of_aemeasurable hf' MeasurableSet.univ,
      Measure.map_apply (target_measurable _ _) MeasurableSet.univ, preimage_univ, preimage_univ]
    exact hm.trans hν.symm
  have hleft (t : ℝ) :
      (μ.map (fun x => p*h x)).real (Ioi (p*(1+t))) = μ.real {x | t < h x - 1} := by
    rw [measureReal_def, Measure.map_apply_of_aemeasurable hf' measurableSet_Ioi,
      measureReal_def]
    have he : (fun x => p*h x) ⁻¹' Ioi (p*(1+t)) = {x | t < h x - 1} := by
      ext x
      change p*(1+t) < p*h x ↔ t < h x - 1
      rw [mul_lt_mul_iff_right₀ hp]
      constructor <;> intro h' <;> linarith
    rw [he]
  have hright (t : ℝ) (ht : 0 < t) :
      (ν.map (target V p)).real (Ioi (p*(1+t))) = cap B V t - cap A V t := by
    rw [measureReal_def, Measure.map_apply (target_measurable _ _) measurableSet_Ioi]
    have he : target V p ⁻¹' Ioi (p*(1+t)) = {x | t < Real.sqrt (V/x)} := by
      ext x
      change p*(1+t) < p*(1 + Real.sqrt (V/x)) ↔ _
      rw [mul_lt_mul_iff_right₀ hp, add_lt_add_iff_left]
      rfl
    rw [he]
    exact rank_tail ha hab ht
  constructor
  · intro heq t ht
    rw [← hleft, heq]
    exact hright t ht
  intro htail
  have hpairs (t : ℝ) (ht : 0 < t) :
      (μ.map (fun x => p*h x)).real (Ioi (p*(1+t))) =
        (ν.map (target V p)).real (Ioi (p*(1+t))) := by
    rw [hleft, hright t ht, htail t ht]
  have he (z : ℝ) :
      (μ.map (fun x => p*h x)).real (Ioi z) = (ν.map (target V p)).real (Ioi z) := by
    rcases lt_or_ge p z with h | h
    · have ht : 0 < z/p - 1 := sub_pos.mpr ((one_lt_div hp).mpr h)
      have hpz : p*(1+(z/p-1)) = z := by field_simp; ring
      simpa only [hpz] using hpairs _ ht
    · let t := Real.sqrt (V/B)
      have hb := ha.trans_lt hab
      have ht : 0 < t := Real.sqrt_pos.mpr (by positivity)
      have htb : V / t^2 = B := by
        rw [show t^2 = V/B from Real.sq_sqrt (by positivity)]
        field_simp
      have hsub : Ioi (p*(1+t)) ⊆ Ioi z := Ioi_subset_Ioi (by nlinarith)
      have hcap : cap B V t - cap A V t = B-A := by
        rw [cap, cap, htb, min_self, min_eq_left hab.le]
      refine le_antisymm ?_ ?_
      · apply le_trans (measureReal_mono (subset_univ _))
        rw [hu]
        refine le_trans ?_ (measureReal_mono hsub)
        rw [hright t ht,hcap,measureReal_def,
          Measure.map_apply (target_measurable _ _) MeasurableSet.univ, preimage_univ]
        exact hν.le
      · apply le_trans (measureReal_mono (subset_univ _))
        refine le_trans ?_ (measureReal_mono hsub)
        rw [hpairs t ht,hright t ht,hcap,measureReal_def,
          Measure.map_apply (target_measurable _ _) MeasurableSet.univ, preimage_univ]
        exact hν.le
  apply Measure.ext_of_Iic
  intro z
  rw [← compl_Ioi, ← ofReal_measureReal, ← ofReal_measureReal (μ := ν.map (target V p)),
    measureReal_compl measurableSet_Ioi, measureReal_compl measurableSet_Ioi, hu, he]

end CommonExtrema
