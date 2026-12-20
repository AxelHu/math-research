import TangentChains.ContactSequence

/-! The limiting combination agrees with the original maximum at
every sufficiently late new contact. Only persistence of strictly
positive coefficients is required. -/

noncomputable section
namespace TangentChains.Reduction

open Filter Topology
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {F : ι → E →ₗ[ℝ] ℝ} {R : E → ℝ}

def ContactLimit (K : Set E) (R : E → ℝ) (g : E →ₗ[ℝ] ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ q ∈ DualFace K R,
    ‖LinearMap.toContinuousLinearMap (q-g)‖ < ε ∧
      ∃ p ∈ K, 0 < R p ∧ q p = 0 ∧ g p = R p

theorem supporting_limit [Fintype ι] (hc : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ p ∈ K, 0 ≤ R p) (hs : ¬Stable K R) :
    ∃ a ∈ stdSimplex ℝ ι, average F a ∈ DualFace K R ∧ ContactLimit K R (average F a) := by
  obtain ⟨u,q,x,hu,hq,ht,hx,hp,hz,he⟩ := lift_contacts hc hm hr hs
  obtain ⟨a,ha,φ,hφ,hlim⟩ := (isCompact_stdSimplex ℝ ι).tendsto_subseq hu
  let g := average F a
  have hl (p : E) : Tendsto (fun j => q (φ j) p) atTop (𝓝 (g p)) := by
    have h₁ := (ht p).comp hφ.tendsto_atTop
    have h₂ := ((average_continuous F p).tendsto a).comp hlim
    simpa only [Function.comp_def,sub_add_cancel,zero_add] using h₁.add h₂
  have hg : g ∈ DualFace K R := by
    intro p hp'
    have hn := ge_of_tendsto (hl p) (Eventually.of_forall fun j => (hq (φ j) p hp').1)
    exact ⟨hn,fun he => le_antisymm ((average_le ha hm hp').trans_eq he) hn⟩
  have hi : ∀ᶠ j in atTop, ∀ i, 0 < a i → 0 < u (φ j) i := by
    apply eventually_all.mpr
    intro i
    by_cases hi : 0 < a i
    · exact ((tendsto_pi_nhds.mp hlim i).eventually (lt_mem_nhds hi)).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (hi h).elim
  have hv (p : E) (_ : p ∈ Set.univ) :
      Tendsto (fun j => (q (φ j) - g) p) atTop (𝓝 0) := by
    simpa only [LinearMap.sub_apply,sub_self] using (hl p).sub_const (g p)
  have hn := norm_of_pointwise (f := fun j => q (φ j) - g) Submodule.span_univ hv
  refine ⟨a,ha,hg,?_⟩
  intro ε hε
  obtain ⟨j,hj,hj'⟩ := (hi.and (Metric.tendsto_nhds.mp hn ε hε)).exists
  rw [dist_zero_right] at hj'
  exact ⟨q (φ j),hq _,hj',x (φ j),hx _,hp _,hz _,
    average_transfer (hu _) ha hm (hx _) (he _) hj⟩

end TangentChains.Reduction
