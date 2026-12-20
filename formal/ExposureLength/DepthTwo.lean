import ExposureLength.PolarStrict

/-! The two-form domination test transfers weak positivity on a
zero face of K to the entire corresponding face of the polar. -/

noncomputable section
namespace TangentChains.Depth

open Reduction Sections
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {R : E → ℝ} {F : ι → E →ₗ[ℝ] ℝ}
    {x : E} {h q L : E →ₗ[ℝ] ℝ}

theorem no_domination [Fintype ι] {T : E → ℝ} (hc : ConeHyp K)
    (hx : x ∈ polar K R) (hh : h ∈ DualFace K R) (hp : 0 < h x)
    (hz : ∀ p ∈ zeros K R, ∀ i, F i p = 0)
    (hf : ∀ i, F i x ≤ 0) (hm : MaximumOn K F T) : UnboundedRatio K T h := by
  intro c hcn
  let G (i : ι) := c • F i - h
  have hz' (p : E) (h0 : p ∈ zeros K R) (i : ι) : G i p = 0 := by
    unfold G
    rw [LinearMap.sub_apply,LinearMap.smul_apply,hz p h0 i,(hh _ h0.1).2 h0.2,
      smul_zero,sub_zero]
  have hg (i : ι) : G i x < 0 :=
    sub_neg.mpr ((mul_nonpos_of_nonneg_of_nonpos hcn (hf i)).trans_lt hp)
  obtain ⟨p,hpk,he⟩ := strict_to_cone hc hx hz' hg
  obtain ⟨i,hi⟩ := (hm _ hpk).2
  refine ⟨p,hpk,?_⟩
  rw [← hi]
  exact sub_neg.mp (he i)

theorem sign_on_face (hc : ConeHyp K) (hd : DominationFor K (Fin 2))
    (hx : x ∈ polar K R) (hh : h ∈ DualFace K R) (hp : 0 < h x)
    (hq : q ∈ DualFace K R) (he : q x = 0)
    (hz : ∀ p ∈ zeros K R, L p = 0) (hl : ∀ p ∈ K, q p = 0 → 0 ≤ L p) :
    0 ≤ L x := by
  by_contra! hn
  let t := -(L x) / h x
  have ht : 0 < t := div_pos (neg_pos.mpr hn) hp
  let G := adjoin q (fun _ : Unit => L + t • h)
  obtain ⟨T,hm⟩ := maximum_exists K G
  have hg (i : Option Unit) : G i x ≤ 0 := by
    cases i with
    | none => exact he.le
    | some _ =>
      change L x + (-(L x) / h x) * h x ≤ 0
      rw [div_mul_cancel₀ _ hp.ne',add_neg_cancel]
  have hg' (p : E) (h0 : p ∈ zeros K R) (i : Option Unit) : G i p = 0 := by
    cases i with
    | none => exact (hq _ h0.1).2 h0.2
    | some _ =>
      change L p + t * h p = 0
      rw [hz p h0,(hh _ h0.1).2 h0.2,mul_zero,add_zero]
  have hu := no_domination hc hx hh hp hg' hg hm
  have hq' (p : E) (hpk : p ∈ K) : q p ≤ T p := (hm p hpk).1 none
  have hr (p : E) (hpk : p ∈ K) : 0 ≤ T p := (hq p hpk).1.trans (hq' p hpk)
  have hf : h ∈ DualFace K T := by
    intro p hpk
    refine ⟨(hh p hpk).1,fun hv => ?_⟩
    have hq0 := le_antisymm ((hq' p hpk).trans_eq hv) (hq p hpk).1
    have hw : L p + t * h p ≤ 0 := ((hm p hpk).1 (some ())).trans_eq hv
    have ht' : t * h p ≤ 0 := by linarith only [hw,hl p hpk hq0]
    have hb := nonpos_of_mul_nonpos_right ht' ht
    exact le_antisymm hb (hh p hpk).1
  exact hu.not_domination hm hr hf (by simp) hd

end TangentChains.Depth
