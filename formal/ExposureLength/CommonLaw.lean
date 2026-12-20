import ExposureLength.ContactReach

/-! A single recursion gives both first failures, and tests the
margin and size assertions for actual finite-measure models. -/

noncomputable section
namespace TangentChains.Difference

open Reduction Sections Length ChainOptima.Positive
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K C X : Set E} {h g q : E →ₗ[ℝ] ℝ} {r m : ℕ}
    {F : ι → E →ₗ[ℝ] ℝ} {R : E → ℝ}

variable [FiniteDimensional ℝ E]

theorem small_ratio_iff (hc : ConeHyp K) :
    ¬DominationFor K (Fin (r+1)) ↔ SmallRatio K r := by
  refine ⟨?_,fun h => h.test.failure hc⟩
  intro hd
  unfold DominationFor at hd
  push Not at hd
  obtain ⟨F,R,hm,hr,h,hh,hu⟩ := hd
  obtain ⟨n,hn,_,he⟩ := ratio_test_of_failure hc hm hr hh hu
  rw [Fintype.card_fin] at hn
  exact he r (by omega)

theorem small_contact_iff (hc : ConeHyp K) :
    ¬StableFor K (Fin (r+1)) ↔ SmallContact K r := by
  refine ⟨?_,fun h => h.test.failure hc⟩
  intro hs
  unfold StableFor at hs
  push Not at hs
  obtain ⟨F,R,hm,hr,hfail⟩ := hs
  obtain ⟨n,hn,_,he⟩ := contact_test_of_failure hc hm hr hfail
  rw [Fintype.card_fin] at hn
  exact he r (by omega)

theorem ratio_iff (hc : ConeHyp K) :
    ¬DominationFor K (Fin (r+1)) ↔ RatioTest K r :=
  ⟨fun h => ((small_ratio_iff hc).mp h).test,RatioTest.failure hc⟩

theorem contact_iff (hc : ConeHyp K) :
    ¬StableFor K (Fin (r+1)) ↔ ContactTest K r :=
  ⟨fun h => ((small_contact_iff hc).mp h).test,ContactTest.failure hc⟩

theorem defect_iff_ratio (hc : ConeHyp K) :
    Defect K (r+1) ↔ RatioTest K r :=
  (failure_iff_defect hc).symm.trans (ratio_iff hc)

theorem contact_implies_ratio (hc : ConeHyp K) (hs : ContactTest K r) : RatioTest K r :=
  (ratio_iff hc).mp fun hd => hs.failure hc hd.stable

theorem dense_iff_contact (hc : ConeHyp K) (hd : ExposedDense K) :
    RatioTest K r ↔ ContactTest K r :=
  (ratio_iff hc).symm.trans ((dense_iff_stable hc hd).not.trans (contact_iff hc))

theorem margin_iff (hc : ConeHyp K) (hk : Submodule.span ℝ K = ⊤) :
    ¬AllMargins K (Fin (r+1)) ↔ RatioTest K r :=
  (domination_iff_all hc hk).not.symm.trans (ratio_iff hc)

theorem cores_iff (hc : ConeHyp K) (hk : Submodule.span ℝ K = ⊤) :
    ¬AllBounded K (Fin (r+1)) ↔ ContactTest K r :=
  ((stable_iff_all hc hk).trans all_iff_sizes).not.symm.trans (contact_iff hc)

end TangentChains.Difference
