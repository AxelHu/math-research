import ConditionalPowers.PhysicalBandDensity
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic
noncomputable section
open MeasureTheory MeasureTheory.Measure Set Function
open scoped ENNReal NNReal
namespace ConditionalPowers.OriginalRegularCoordinate
open PhysicalBandDensity
variable {X Y:Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
/-- All three regularity features survive an invertible linear output
change, without assuming it preserves volume or is an isometry. -/
theorem linear (e:X≃L[ℝ]Y) (μ:Measure X) (reg:PhysicalBandDensity.Regular μ):PhysicalBandDensity.Regular (μ.map e):=by
  obtain ⟨g,law,integ,⟨ε,he,lp⟩,C,β,hC,hβ,shift⟩:=reg
  let m: X≃ᵐY:=e.toHomeomorph.toMeasurableEquiv
  let a:ℝ≥0:=addHaarScalarFactor ((volume:Measure X).map e) (volume:Measure Y)
  have ha:0<a:=addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have vmap:(volume:Measure X).map m=(a:ℝ≥0∞) • (volume:Measure Y):=isAddLeftInvariant_eq_smul ((volume:Measure X).map e) _
  let f:=fun y:Y=>g (m.symm y)
  have eg:f ∘ m=g:=by funext x;simp [f]
  have mapped:(μ.map m)=((volume:Measure X).map m).withDensity (fun y=>ENNReal.ofReal (f y)):=by
    ext s hs;rw [m.map_apply,law,withDensity_apply _ (m.measurable hs),withDensity_apply _ hs,
      Measure.restrict_map m.measurable hs,lintegral_map_equiv]
    simp [f]
  have a0:(a:ℝ≥0∞)≠0:=by exact_mod_cast ha.ne'
  have gi:Integrable f ((volume:Measure X).map m):=(integrable_map_equiv m f).mpr (eg ▸ integ)
  have gp:MemLp f (ENNReal.ofReal (1+ε)) ((volume:Measure X).map m):=m.memLp_map_measure_iff.mpr (eg ▸ lp)
  rw [vmap] at gi gp
  have fi:= (integrable_smul_measure a0 ENNReal.coe_ne_top).mp gi
  have fp:MemLp f (ENNReal.ofReal (1+ε)) (volume:Measure Y):=by
    simpa only [smul_smul,ENNReal.inv_mul_cancel a0 ENNReal.coe_ne_top,one_smul] using gp.smul_measure (ENNReal.inv_ne_top.mpr a0)
  let K:=max 1 ‖e.symm.toContinuousLinearMap‖
  have hK:0<K:=lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨fun y=>(a:ℝ)*f y,?_,fi.const_mul _,⟨ε,he,fp.const_mul _⟩,C*K^β,β,by positivity,hβ,?_⟩
  · change μ.map m=_
    rw [mapped,vmap,withDensity_smul_measure,←withDensity_smul' _ _ ENNReal.coe_ne_top]
    congr 1;funext y;change (a:ℝ≥0∞)*ENNReal.ofReal (f y)=_
    change (a:ℝ≥0∞)*ENNReal.ofReal (f y)=ENNReal.ofReal ((a:ℝ)*f y)
    rw [ENNReal.ofReal_mul (show 0≤(a:ℝ) from a.property)];simp
  · intro h
    let H:=fun y:Y=>‖f (y+h)-f y‖
    have eq (y:Y):‖(a:ℝ)*f (y+h)-(a:ℝ)*f y‖=(a:ℝ)*H y:=by rw [←mul_sub,norm_mul];change ‖(a:ℝ)‖*H y=(a:ℝ)*H y;rw [Real.norm_of_nonneg (show 0≤(a:ℝ) from a.property)]
    simp_rw [eq];rw [integral_const_mul]
    have push:(a:ℝ)*(∫ y,H y) = ∫ x,‖g (x+e.symm h)-g x‖:=by
      calc
        _=∫ y,H y ∂((volume:Measure X).map m):=by rw [vmap,integral_smul_measure];rfl
        _=_:=by rw [integral_map_equiv];apply integral_congr_ae;exact ae_of_all _ fun x=>by change ‖g (e.symm (e x+h))-g (e.symm (e x))‖=_;rw [map_add,e.symm_apply_apply]
    rw [push]
    have hn:‖e.symm h‖≤K*‖h‖:=(e.symm.toContinuousLinearMap.le_opNorm h).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
    calc
      _≤C*‖e.symm h‖^β:=shift _
      _≤C*(K*‖h‖)^β:=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) hn hβ.le) hC.le
      _=_:=by rw [Real.mul_rpow hK.le (norm_nonneg _)];ring
#print axioms linear
end ConditionalPowers.OriginalRegularCoordinate
