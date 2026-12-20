import ConditionalPowers.OriginalDustPlanar
import Mathlib.Tactic
noncomputable section
open Set Function Metric MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace ConditionalPowers.OriginalDustPlanarLaw
open OriginalDustWords OriginalDustSource OriginalDustBlocks OriginalDustIFS OriginalDustPlanar
theorem atOne (a:Pair):Measurable (step a):=by unfold OriginalDustPlanar.step;fun_prop
theorem digitMap (w:Word 1): (cond ω (cell w)).map P=μ.map (step (w 0)):=by
  have full:∀ᵐ x ∂cond ω (cell w),x∈cell w:=by
    have m:MeasurableSet (cell w):=(readM 1) (measurableSet_singleton _)
    exact (Measure.smul_absolutelyContinuous (μ:=ω.restrict (cell w)) (c:=(ω (cell w))⁻¹)).ae_le (ae_restrict_mem m)
  have agree:P=ᵐ[cond ω (cell w)](step (w 0) ∘ P) ∘ drop 1:=by
    filter_upwards [full] with x hx
    have k:x 0=w 0:=congrFun (show wordAt 1 x=w from hx) 0
    have eq:prepend (w 0) (drop 1 x)=x:=by funext j;cases j with
      | zero=>exact k.symm
      | succ j=>change x (1+j)=x (j+1);rw [Nat.add_comm]
    change P x=step (w 0) (P (drop 1 x));rw [←branch,eq]
  rw [Measure.map_congr agree,←Measure.map_map ((atOne _).comp continuousP.measurable) (dropM 1),tailLaw,μ,Measure.map_map (atOne _) continuousP.measurable]
theorem original:μ=∑ w:Word 1,(4:ℝ≥0∞)⁻¹ • μ.map (step (w 0)):=by
  have eq:=sum_meas_smul_cond_fiber (readM 1) ω
  change ω.map P=_
  conv_lhs=>rw [←eq]
  rw [←Measure.sum_fintype,Measure.map_sum continuousP.measurable.aemeasurable,Measure.sum_fintype]
  apply Finset.sum_congr rfl;intro w _
  rw [Measure.map_smul];change ω (cell w) • _=_;rw [mass,pow_one];congr 1;exact digitMap w
theorem similarity (a:Pair) (x y:ℝ×ℝ):dist (step a x) (step a y)=(1/4:ℝ)*dist x y:=by
  have diff (d u v:ℝ):dist ((3*d+u)/4) ((3*d+v)/4)=(1/4:ℝ)*dist u v:=by
    simp only [Real.dist_eq]
    rw [show (3*d+u)/4-(3*d+v)/4=(1/4)*(u-v) by ring,abs_mul,abs_of_pos (by norm_num:(0:ℝ)<1/4)]
  rw [Prod.dist_eq,Prod.dist_eq]
  change max (dist ((3*a.1.val+x.1)/4) ((3*a.1.val+y.1)/4)) (dist ((3*a.2.val+x.2)/4) ((3*a.2.val+y.2)/4))=_
  rw [diff,diff,mul_max_of_nonneg _ _ (by norm_num:0≤(1/4:ℝ))]
#print axioms original
#print axioms similarity
end ConditionalPowers.OriginalDustPlanarLaw
