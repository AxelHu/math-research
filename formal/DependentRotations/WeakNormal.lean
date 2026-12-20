import DependentRotations.WeakIndex
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.GroupTheory.GroupAction.ConjAct

/-!
# A compact normal subgroup and its Haar probability

The normalized section is chosen algebraically. Continuity of the
section, even measurability on the quotient, is not required.
-/

noncomputable section
namespace DependentRotations.Mixing
open MeasureTheory

variable {K : Type*} [Group K] (H : Subgroup K) [H.Normal]

def normalizedLift (i : K ⧸ H) : K := ((1 : K ⧸ H).out)⁻¹ * i.out

theorem label_lift (i : K ⧸ H) : QuotientGroup.mk' H (normalizedLift H i) = i := by
  have h (j : K ⧸ H) : QuotientGroup.mk' H j.out = j := Quotient.out_eq j
  rw [normalizedLift, map_mul, map_inv, h, h, inv_one, one_mul]

theorem normalizedLift_one : normalizedLift H 1 = 1 := inv_mul_cancel _

variable [TopologicalSpace K] [IsTopologicalGroup K] [MeasurableSpace K]
  [BorelSpace K] [CompactSpace H] (μ : Measure H) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

theorem conj_preserves_haar (k : K) :
    MeasurePreserving (MulAut.conjNormal k : MulAut H) μ μ := by
  let f := (MulAut.conjNormal k : MulAut H).toMonoidHom
  have hc : Continuous f := by
    apply Continuous.subtype_mk
    exact (continuous_const.mul continuous_subtype_val).mul continuous_const
  have hs : Function.Surjective f := (MulAut.conjNormal k : MulAut H).surjective
  haveI : (Measure.map f μ).IsHaarMeasure :=
    Measure.isHaarMeasure_map_of_isFiniteMeasure μ f hc hs
  haveI : IsProbabilityMeasure (Measure.map f μ) := Measure.isProbabilityMeasure_map
    hc.measurable.aemeasurable
  exact ⟨hc.measurable, Measure.isHaarMeasure_eq_of_isProbabilityMeasure (Measure.map f μ) μ⟩

def kernelData (d : K → K → ℝ)
    (hl : ∀ x g h, d (x*g) (x*h) = d g h)
    (hr : ∀ x g h, d (g*x) (h*x) = d g h) :
    CosetData K (K ⧸ H) μ (fun g h => d g h) where
  incl := H.subtype
  label := QuotientGroup.mk' H
  lift := normalizedLift H
  injective := Subtype.val_injective
  kernel g := (QuotientGroup.eq_one_iff _).mpr g.property
  exact_at k hk := ⟨⟨k, (QuotientGroup.eq_one_iff _).mp hk⟩, rfl⟩
  right_inv := label_lift H
  lift_one := normalizedLift_one H
  twist k := (MulAut.conjNormal k : MulAut H)
  twist_eq k g := MulAut.conjNormal_apply k g
  twist_mp := conj_preserves_haar H μ
  twist_dist k g h := by
    change d (k*g.val*k⁻¹) (k*h.val*k⁻¹) ≤ d g h
    rw [hr, hl]

end DependentRotations.Mixing
