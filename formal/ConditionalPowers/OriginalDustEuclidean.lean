import ConditionalPowers.OriginalDustPlanarLaw
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic
noncomputable section
open Set Function Metric MeasureTheory
open scoped ENNReal
namespace ConditionalPowers.OriginalDustEuclidean
open OriginalDustWords OriginalDustSource OriginalDustPlanar
abbrev e:(ℝ×ℝ)≃L[ℝ]ℂ:=Complex.equivRealProdCLM.symm
def S:Set ℂ:=e '' D
def ν:Measure ℂ:=μ.map e
def φ (a:Pair) (z:ℂ):ℂ:=e (OriginalDustPlanar.step a (0:ℝ×ℝ))+(1/4:ℝ) • z
def g (t:ℝ):ℂ→L[ℝ]ℝ:=Complex.reCLM+t • Complex.imCLM
theorem commute (a:Pair) (x:ℝ×ℝ):φ a (e x)=e (OriginalDustPlanar.step a x):=by
  have aff:OriginalDustPlanar.step a x=OriginalDustPlanar.step a (0:ℝ×ℝ)+(1/4:ℝ) • x:=by
    ext <;>simp [OriginalDustPlanar.step] <;>ring
  rw [aff,map_add,map_smul];rfl
theorem sim (a:Pair) (x y:ℂ):dist (φ a x) (φ a y)=(1/4:ℝ)*dist x y:=by
  unfold φ;rw [dist_add_left]
  have h:=dist_smul₀ (1/4:ℝ) x y
  simpa only [Real.norm_eq_abs,abs_of_pos (by norm_num:(0:ℝ)<1/4)] using h
theorem carrier (a:Pair):φ a '' S=e '' (OriginalDustPlanar.step a '' D):=by
  rw [S,image_image,image_image];congr 1;funext x;exact commute a x
theorem components:S=⋃ a:Pair,φ a '' S:=by
  conv_lhs=>rw [S,split,image_iUnion]
  simp_rw [carrier]
theorem separated {a b:Pair} (ne:a≠b):Disjoint (φ a '' S) (φ b '' S):=by
  rw [carrier,carrier,Set.disjoint_left];rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,eq⟩
  exact (Set.disjoint_left.mp (separate ne)) hx (e.injective eq ▸ hy)
theorem weights:ν=∑ w:Word 1,(4:ℝ≥0∞)⁻¹ • ν.map (φ (w 0)):=by
  change μ.map e=_
  conv_lhs=>rw [OriginalDustPlanarLaw.original]
  rw [←Measure.sum_fintype,Measure.map_sum e.continuous.measurable.aemeasurable,Measure.sum_fintype]
  apply Finset.sum_congr rfl;intro w _
  have meas:Measurable (φ (w 0)):=by unfold φ;fun_prop
  rw [Measure.map_smul,ν,Measure.map_map e.continuous.measurable (OriginalDustPlanarLaw.atOne _),Measure.map_map meas e.continuous.measurable]
  congr 2;funext z;exact (commute _ _).symm
theorem linearImage (t:ℝ):K t=g t '' S ∧ law t=ν.map (g t):=by
  have eq:(g t ∘ e)=proj t:=by funext x;change (e x).re+t*(e x).im=x.1+t*x.2;simp [Complex.equivRealProdCLM_symm_apply]
  rw [S,image_image,ν,Measure.map_map (g t).continuous.measurable e.continuous.measurable,eq]
  exact project t
#print axioms sim
#print axioms components
#print axioms separated
#print axioms weights
#print axioms linearImage
end ConditionalPowers.OriginalDustEuclidean
