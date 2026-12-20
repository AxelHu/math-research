import ExposureLength.RatioReach

/-! In the stability test the original combination itself is
attained at the contacts. No displacement of witnesses is needed. -/

noncomputable section
namespace TangentChains.Difference

open Reduction Sections Length ChainOptima.Positive
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K C X : Set E} {h g q : E →ₗ[ℝ] ℝ} {r m : ℕ}
    {F : ι → E →ₗ[ℝ] ℝ} {R : E → ℝ}

variable [FiniteDimensional ℝ E]

theorem nearby_of_limit (hm : MaximumOn K F R)
    (hu : ContactLimit K R g) (s : Finset ι) :
    nearby (sliced K F g s (fun _ => 1)) g (DualFace K R) := by
  intro ε hε
  obtain ⟨q,hq,hn,z,hz,hz',h0,he⟩ := hu ε hε
  refine ⟨q,hq,hn,z,⟨hz,?_⟩,h0,hz'.trans_eq he.symm⟩
  intro i
  change F i z - (1 : ℝ) • g z ≤ 0
  rw [one_smul,he,sub_nonpos]
  exact (hm z hz).1 _

theorem contact_test_of_failure [Fintype ι] (hc : ConeHyp K)
    (hm : MaximumOn K F R) (hr : ∀ z ∈ K, 0 ≤ R z) (hs : ¬Stable K R) :
    ∃ n, n < Fintype.card ι ∧
      n + 1 + Module.finrank ℝ (Submodule.span ℝ (zeros K R)) < Module.finrank ℝ E ∧
      ∀ r ≥ n, SmallContact K r := by
  obtain ⟨a,ha,hg,hu⟩ := supporting_limit hc hm hr hs
  obtain ⟨w,hw,hc'⟩ := face_gauge K R
  obtain ⟨s,_,hsmall,hb,he⟩ := original_face hc hm hr a ha hg hu.positive hw hc'
    (hu.unbounded hg hw hc')
  let g := average F a
  let L (i : s) := F i - (1 : ℝ) • g
  refine ⟨s.card,hsmall,hb,fun r hle => ⟨g,fun z hz => (hg z hz).1,
    subcone K L,fun _ hz => hz.1,subcone_region hc L,subcone_closed hc L,
      small_subcone K L (by simpa only [Fintype.card_coe] using hle),?_⟩⟩
  change nearby (sliced K F g s (fun _ => 1)) g
    (normals K (terminal K (sliced K F g s (fun _ => 1)) g r))
  rw [(he (fun _ => 1) r hle).2]
  exact nearby_of_limit hm hu s

end TangentChains.Difference
