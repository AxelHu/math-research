import ConditionalPowers.OriginalSharpCube
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Tactic
noncomputable section
open Function Set MeasureTheory Measure Metric Real
open scoped ENNReal
namespace ConditionalPowers.OriginalSharpIntervalLaw
open OriginalSharpCube
def half (x:ℝ):ℝ:=(1/2)*x
def right (x:ℝ):ℝ:=1/2+half x
theorem uniform_split:
    m = (2:ℝ≥0∞)⁻¹ • m.map half + (2:ℝ≥0∞)⁻¹ • m.map right:=by
  let I:Set ℝ:=Icc 0 1
  let A:Set ℝ:=Icc 0 (1/2)
  let B:Set ℝ:=Icc (1/2) 1
  let J:=fun y:ℝ=>1/2+y
  have ma:MeasurableSet A:=measurableSet_Icc
  have mb:MeasurableSet B:=measurableSet_Icc
  have pre:half ⁻¹' A=I:=by ext x;change (0≤(1/2:ℝ)*x ∧ (1/2:ℝ)*x≤1/2) ↔ 0≤x ∧ x≤1;constructor <;> rintro ⟨h,k⟩ <;> constructor <;>linarith
  have preJ:J ⁻¹' B=A:=by ext x;change (1/2≤1/2+x ∧ 1/2+x≤1) ↔ 0≤x ∧ x≤1/2;constructor <;> rintro ⟨h,k⟩ <;> constructor <;>linarith
  have mh:Measurable half:=measurable_const.mul measurable_id
  have mj:Measurable J:=measurable_const.add measurable_id
  have first:m.map half=(2:ℝ≥0∞) • volume.restrict A:=by
    change (volume.restrict I).map half=_
    rw [←pre,←Measure.restrict_map mh ma]
    have e:(volume:Measure ℝ).map half=(2:ℝ≥0∞) • volume:=by
      change Measure.map ((1/2:ℝ) * ·) volume=_
      rw [Real.map_volume_mul_left (by norm_num)];norm_num
    rw [e,Measure.restrict_smul]
  have second:m.map right=(2:ℝ≥0∞) • volume.restrict B:=by
    change m.map (J ∘ half)=_
    rw [←Measure.map_map mj mh,first,Measure.map_smul,←preJ,←Measure.restrict_map mj mb]
    rw [(measurePreserving_add_left volume (1/2:ℝ)).map_eq]
  rw [first,second,smul_smul,smul_smul,ENNReal.inv_mul_cancel (by norm_num : (2:ℝ≥0∞)≠0) ENNReal.ofNat_ne_top,one_smul,one_smul]
  have union:A∪Ioc (1/2) 1=I:=by ext x;change (0≤x ∧ x≤1/2 ∨ 1/2<x ∧ x≤1) ↔ 0≤x ∧ x≤1;constructor <;>intro h <;> grind
  have dis:Disjoint A (Ioc (1/2) 1):=Set.disjoint_left.mpr (fun x ha hb=>hb.1.not_ge ha.2)
  change volume.restrict I=volume.restrict A+volume.restrict B
  rw [←union,Measure.restrict_union dis measurableSet_Ioc,restrict_Ioc_eq_restrict_Icc]
#print axioms uniform_split
end ConditionalPowers.OriginalSharpIntervalLaw
