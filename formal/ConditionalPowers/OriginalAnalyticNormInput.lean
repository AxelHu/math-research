import ConditionalPowers.OriginalMixedStarEdges
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Tactic
noncomputable section
open Set Function Filter Topology Asymptotics
open scoped NNReal
namespace ConditionalPowers.OriginalAnalyticNormInput
open OriginalMixedStarEdges
variable {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
/-- At a collision no smoothness of the length is needed: a Lipschitz length vanishing there has square with zero differential. -/
theorem square_zero (N:Y→ℝ) (C:ℝ≥0) (lip:LipschitzWith C N) (z:N 0=0):HasFDerivAt (fun u=>(N u)^2) (0:Y→L[ℝ]ℝ) 0:=by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  apply isLittleO_iff.mpr
  intro ε pos
  have h:C < (C:ℝ)+1:=by linarith
  have hpos:0<(C:ℝ)+1:=by positivity
  have ev:∀ᶠ v in 𝓝 (0:Y),‖N v‖<ε/((C:ℝ)+1):=by
    apply (lip.continuous.norm.continuousAt.tendsto).eventually_lt tendsto_const_nhds
    simpa [z] using div_pos pos hpos
  filter_upwards [ev] with v hv
  have hv':‖N v‖≤(C:ℝ)*‖v‖:=by simpa [z,dist_zero_right] using lip.dist_le_mul v 0
  have hev:‖N v‖*(C:ℝ)≤ε:=by
    exact (mul_le_mul_of_nonneg_left h.le (norm_nonneg _)).trans ((lt_div_iff₀ hpos).mp hv).le
  have step:‖N v‖ * ‖N v‖ ≤ ε * ‖v‖:=calc
    _ ≤ ‖N v‖*((C:ℝ)*‖v‖):=mul_le_mul_of_nonneg_left hv' (norm_nonneg _)
    _ = (‖N v‖*(C:ℝ))*‖v‖:= (mul_assoc ..).symm
    _ ≤ _:=mul_le_mul_of_nonneg_right hev (norm_nonneg v)
  simpa [z,norm_pow,pow_two] using step
/-- Supply the genuine raw norm and its off-origin analyticity. The squared jets demanded by the internal rank computation are constructed, not assumed. -/
def edge (N:Y→ℝ) (C:ℝ≥0) (lip:LipschitzWith C N) (nn:∀ v,0≤N v)
    (hom:∀ (a:ℝ) v,N (a • v)=|a| * N v) (zero:∀ v,N v=0 ↔ v=0)
    (an:∀ v,v≠0 → AnalyticAt ℝ N v):Edge Y:=by
  let Q:=fun v=>(N v)^2
  refine .length N C lip nn hom zero (fderiv ℝ Q) (fun v nv=>( (an v nv).pow 2).fderiv) ?_
  intro v
  by_cases h:v=0
  · subst v;have d:=square_zero N C lip ((zero 0).mpr rfl)
    have f:fderiv ℝ Q 0=0:=d.fderiv
    rw [f];exact d
  · exact ((an v h).pow 2).differentiableAt.hasFDerivAt
/-- Unit-sphere compactness produces the global Lipschitz bound for each norm; it is not an additional inequality to check arm by arm. -/
theorem norm_lipschitz [FiniteDimensional ℝ Y] (p:Seminorm ℝ Y)
    (an:∀ v,v≠0 → AnalyticAt ℝ (fun y=>p y) v):∃ C:ℝ≥0,LipschitzWith C (fun y=>p y):=by
  have cont:ContinuousOn (fun y=>p y) (Metric.sphere (0:Y) 1):=by
    intro v hv
    have vn:‖v‖=(1:ℝ):=by simpa [Metric.mem_sphere] using hv
    exact (an v (by intro h;simp [h] at vn)).continuousAt.continuousWithinAt
  obtain ⟨B,ub⟩:=(isCompact_sphere (0:Y) 1).bddAbove_image cont
  let C:ℝ≥0:=⟨max B 0,le_max_right ..⟩
  have bound (v:Y):p v≤(C:ℝ)*‖v‖:=by
    by_cases hz:v=0
    · simp [hz]
    have hn:=norm_pos_iff.mpr hz
    have u:(‖v‖⁻¹:ℝ) • v ∈ Metric.sphere (0:Y) 1:=by simpa [Metric.mem_sphere] using norm_smul_inv_norm (𝕜:=ℝ) hz
    have h:=ub (mem_image_of_mem _ u)
    change p ((‖v‖⁻¹:ℝ) • v)≤B at h
    rw [map_smul_eq_mul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hn),←div_eq_inv_mul] at h
    exact ((div_le_iff₀ hn).mp h).trans (mul_le_mul_of_nonneg_right (le_max_left ..) hn.le)
  refine ⟨C,LipschitzWith.of_dist_le_mul fun x y=>?_⟩
  rw [dist_eq_norm,dist_eq_norm]
  exact (p.norm_sub_map_le_sub x y).trans (bound (x-y))
/-- A possibly different analytic-off-zero genuine norm on every edge, specified just as a positive seminorm. -/
def normEdge [FiniteDimensional ℝ Y] (p:Seminorm ℝ Y) (zero:∀ v,p v=0 ↔ v=0)
    (an:∀ v,v≠0 → AnalyticAt ℝ (fun y=>p y) v):Edge Y:=
  edge p (norm_lipschitz p an).choose (norm_lipschitz p an).choose_spec
    (fun v=>apply_nonneg p v) (fun a v=>by simpa [Real.norm_eq_abs] using map_smul_eq_mul p a v) zero an
variable {Z:Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
@[simp] theorem val_normEdge [FiniteDimensional ℝ Z] (p:Seminorm ℝ Z) (zero:∀ v,p v=0 ↔ v=0)
    (an:∀ v,v≠0 → AnalyticAt ℝ (fun y=>p y) v) (a y:Z):
    OriginalMixedStarEdges.val (normEdge p zero an) a y=p (y-a):=rfl
#print axioms normEdge
#print axioms square_zero
#print axioms edge
end ConditionalPowers.OriginalAnalyticNormInput
