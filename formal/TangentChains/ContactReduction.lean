import TangentChains.SupportLimit
import TangentChains.Sublist

/-! A criterion for instability using one fixed supporting
combination and nearby members of the same dual face. -/

noncomputable section
namespace TangentChains.Reduction

open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {F : ι → E →ₗ[ℝ] ℝ} {R T : E → ℝ}
    {g h : E →ₗ[ℝ] ℝ}

theorem ContactLimit.positive (hu : ContactLimit K R g) : ∃ x ∈ K, 0 < g x := by
  obtain ⟨_,_,_,p,hp,hr,_,he⟩ := hu 1 one_pos
  exact ⟨p,hp,hr.trans_eq he.symm⟩

theorem ContactLimit.lower (hu : ContactLimit K R g) (hg : g ∈ DualFace K R)
    (hb : ∀ p ∈ K, g p ≤ T p ∧ T p ≤ R p)
    (hf : DualFace K R ⊆ DualFace K T) : ¬Stable K T := by
  rintro ⟨ε,hε,hs⟩
  obtain ⟨q,hq,hn,p,hp,hr,hz,he⟩ := hu ε hε
  have hm : q-g ∈ Submodule.span ℝ (DualFace K T) :=
    Submodule.sub_mem _ (Submodule.subset_span (hf hq)) (Submodule.subset_span (hf hg))
  have hw (x : E) (hx : x ∈ K) : 0 ≤ T x + (q-g) x := by
    rw [LinearMap.sub_apply]
    linarith only [(hb x hx).1,(hq x hx).1]
  have ht := le_antisymm (hb p hp).2 (he.symm.trans_le (hb p hp).1)
  have h0 := (hs _ hm hn hw p hp).mp (by rw [LinearMap.sub_apply,hz,he,ht]; ring)
  exact hr.ne' (ht.symm.trans h0)

theorem unstable_iff_contact [Fintype ι] (hc : ConeHyp K) (hm : MaximumOn K F R)
    (hr : ∀ p ∈ K, 0 ≤ R p) :
    ¬Stable K R ↔ ∃ a ∈ stdSimplex ℝ ι, average F a ∈ DualFace K R ∧
      ContactLimit K R (average F a) := by
  refine ⟨supporting_limit hc hm hr,?_⟩
  rintro ⟨a,ha,hg,hu⟩
  exact hu.lower hg (fun _ hp => ⟨average_le ha hm hp,le_rfl⟩) (Set.Subset.refl _)

def Controls (K : Set E) (R : E → ℝ) (h : E →ₗ[ℝ] ℝ) : Prop :=
  ∀ f ∈ Submodule.span ℝ (DualFace K R), ∀ p ∈ K,
    |f p| ≤ ‖LinearMap.toContinuousLinearMap f‖ * h p

theorem Controls.zero (hb : Controls K R h) (hp : ∀ x ∈ K, T x = 0 → h x = 0) :
    DualFace K R ⊆ DualFace K T := by
  intro f hf x hx
  refine ⟨(hf x hx).1,fun hz => ?_⟩
  have hh := hb f (Submodule.subset_span hf) x hx
  rw [hp x hx hz,mul_zero] at hh
  exact abs_nonpos_iff.mp hh

theorem ContactLimit.unbounded (hu : ContactLimit K R g) (hg : g ∈ DualFace K R)
    (hh : h ∈ DualFace K R) (hb : Controls K R h) : UnboundedRatio K R h := by
  intro c hc
  have hp := add_pos_of_nonneg_of_pos hc one_pos
  obtain ⟨q,hq,hn,p,hk,hr,hz,he⟩ := hu _ (inv_pos.mpr hp)
  have hm : q-g ∈ Submodule.span ℝ (DualFace K R) :=
    Submodule.sub_mem _ (Submodule.subset_span hq) (Submodule.subset_span hg)
  have hh' := (hb _ hm _ hk).trans (mul_le_mul_of_nonneg_right hn.le (hh p hk).1)
  rw [LinearMap.sub_apply,hz,he,zero_sub,abs_neg,abs_of_pos hr,le_inv_mul_iff₀ hp] at hh'
  exact ⟨p,hk,by linarith only [hh',hr]⟩

end TangentChains.Reduction
