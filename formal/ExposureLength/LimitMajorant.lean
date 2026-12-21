import ExposureLength.LimitUnique

/-! A prescribed limiting positive minorant can be replaced by
a dominating convex combination of the original rows. The old
contacts persist, with exactly translated perturbations. -/

noncomputable section
namespace TangentChains.LimitRank

open Reduction Deletion Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {R : E → ℝ} {g h f : E →ₗ[ℝ] ℝ}
    {D : Submodule ℝ (E →ₗ[ℝ] ℝ)} {x : E}

variable [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι] {F : ι → E →ₗ[ℝ] ℝ}

theorem Support.raise (a : Support K R g) (hle : ∀ x ∈ K, g x ≤ h x)
    (hup : ∀ x ∈ K, h x ≤ R x) : Support K R h := by
  have hh : h ∈ DualFace K R := by
    intro x hx
    have hpos := (a.normal x hx).1.trans (hle _ hx)
    exact ⟨hpos,fun hz => le_antisymm ((hup x hx).trans_eq hz) hpos⟩
  refine ⟨hh,hup,?_⟩
  intro ε hε
  obtain ⟨q,hq,hn,x,hx,hp,hz,he⟩ := a.contact ε hε
  have hc : h x = R x := le_antisymm (hup x hx) (he.symm.trans_le (hle x hx))
  refine ⟨q+(h-g),?_,?_,x,hx,hp,?_,hc⟩
  · intro y hy
    rw [LinearMap.add_apply,LinearMap.sub_apply]
    refine ⟨add_nonneg (hq y hy).1 (sub_nonneg.mpr (hle y hy)),?_⟩
    intro hy'
    rw [(hq y hy).2 hy',(hh y hy).2 hy',(a.normal y hy).2 hy',sub_zero,add_zero]
  · rw [show q+(h-g)-h = q-g from by abel]
    exact hn
  rw [LinearMap.add_apply,LinearMap.sub_apply,hz,hc,he,sub_self,add_zero]

theorem Support.majorant (a : Support K R g) (hk : ConeHyp K) (hm : MaximumOn K F R) :
    ∃ w ∈ stdSimplex ℝ ι, Support K R (average F w) ∧ ∀ x ∈ K, g x ≤ average F w x := by
  have h0 (x) (hx : x ∈ K) : 0 ≤ R x + (-g) x := by
    rw [LinearMap.neg_apply,← sub_eq_add_neg]
    exact sub_nonneg.mpr (a.below _ hx)
  obtain ⟨w,hw,he⟩ := support_average hk hm h0
  have hl (x) (hx : x ∈ K) : g x ≤ average F w x := by
    have h' := he x hx
    rw [LinearMap.add_apply,LinearMap.neg_apply,← sub_eq_add_neg] at h'
    exact sub_nonneg.mp h'
  exact ⟨w,hw,a.raise hl (fun _ hx => average_le hw hm hx),hl⟩

theorem Support.original_low (a : Support K R g) (hk : ConeHyp K) (hm : MaximumOn K F R)
    (hd : finrank ℝ E ≤ finrank ℝ (flatSpace K R) + 3) :
    ∃ w ∈ stdSimplex ℝ ι, average F w = g := by
  obtain ⟨w,hw,b,_⟩ := a.majorant hk hm
  exact ⟨w,hw,unique_low_codimension a b hd⟩

end TangentChains.LimitRank
