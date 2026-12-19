import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic
noncomputable section
open Set Metric MeasureTheory
namespace ConditionalPowers.OriginalRegularCones
variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
/-- Both arguments move: controlling only the error at the centre of the patch would not suffice for a much smaller stopped cylinder inside that patch. -/
theorem patch {f:X→Y} {z:X} {D:X→L[ℝ]Y} (df:HasStrictFDerivAt f D z) (nz:D≠0)
    {ε:ℝ} (he:0<ε) : ∃ L:X→L[ℝ]ℝ, ‖L‖=1 ∧ ∃ U:Set X, IsOpen U ∧ z∈U ∧
    ∀ x∈U,∀ y∈U,f x=0→f y=0→ |L (y-x)|≤ ε*dist y x :=by
  classical
  obtain ⟨v,hv⟩:∃ v:X,D v≠0:=by by_contra! h;apply nz;ext u;exact h u
  obtain ⟨g,ng,hit⟩:=exists_dual_vector ℝ (D v) (norm_ne_zero_iff.mpr hv)
  let A:=g.comp D
  have a:A≠0:=by
    intro h
    have eq: A v=0:=by rw [h];rfl
    exact (norm_ne_zero_iff.mpr hv) (hit.symm.trans eq)
  have na:=norm_pos_iff.mpr a
  let L:=‖A‖⁻¹ • A
  have nl:‖L‖=1:=(norm_smul_of_nonneg (inv_nonneg.mpr na.le) A).trans (inv_mul_cancel₀ na.ne')
  have ds:HasStrictFDerivAt (fun x=>g (f x)) A z:=g.hasStrictFDerivAt.comp z df
  obtain ⟨U,V,oU,zU,oV,zV,sub⟩:=mem_nhds_prod_iff'.mp (ds.isLittleO.bound (mul_pos he na))
  refine ⟨L,nl,U∩V,oU.inter oV,⟨zU,zV⟩,?_⟩
  intro x hx y hy fx fy
  have h:=sub (show (y,x)∈U ×ˢ V from ⟨hy.1,hx.2⟩)
  change ‖g (f y)-g (f x)-A (y-x)‖≤(ε*‖A‖)*‖y-x‖ at h
  simp only [fy,fx,map_zero,sub_zero,zero_sub,norm_neg,Real.norm_eq_abs] at h
  change |‖A‖⁻¹ * A (y-x)|≤_
  rw [abs_mul,abs_of_pos (inv_pos.mpr na),←div_eq_inv_mul,div_le_iff₀ na,dist_eq_norm]
  nlinarith only [h]
/-- A different normal may be chosen for each fine cylinder, but its width and observation scale are uniform on the entire compact set. -/
theorem compact {K:Set X} (cp:IsCompact K) {f:X→Y} (zero:∀ x∈K,f x=0)
    (reg:∀ x∈K,∃ D:X→L[ℝ]Y,HasStrictFDerivAt f D x ∧ D≠0)
    {ε:ℝ} (he:0<ε) : ∃ δ>0,∀ x∈K,∃ L:X→L[ℝ]ℝ, ‖L‖=1 ∧
    ∀ y∈K,dist y x<δ→ |L (y-x)|≤ε*dist y x :=by
  classical
  have p (z:K):=let ⟨_,df,nz⟩:=reg z z.2;patch df nz he
  choose L hL U op mem h using p
  obtain ⟨δ,hδ,d⟩:=lebesgue_number_lemma_of_metric cp op (show K⊆⋃ z:K,U z from fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,mem _⟩)
  refine ⟨δ,hδ,?_⟩;intro x hx;obtain ⟨z,sub⟩:=d x hx;refine ⟨L z,hL z,?_⟩
  intro y hy dy;exact h z x (sub (mem_ball_self hδ)) y (sub dy) (zero _ hx) (zero _ hy)
#print axioms compact
end ConditionalPowers.OriginalRegularCones
