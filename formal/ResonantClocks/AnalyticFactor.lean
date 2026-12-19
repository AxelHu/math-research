import ResonantClocks.AnalyticFactorChart

/-! A local analytic factor through a map at a point of locally maximal
rank. There is no assumption that the map itself is a submersion. -/
noncomputable section
namespace ResonantClocks.Factor
open Set Filter Topology Metric Module
variable {P Q E Y Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

theorem split (D : E →L[ℝ] Y) :
    ∃ (R : E →L[ℝ] D.ker) (L : Y →L[ℝ] D.range) (e : E ≃L[ℝ] D.ker × D.range),
      R.prod (L.comp D) = e.toContinuousLinearMap := by
  obtain ⟨r,hr⟩ := D.ker.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr D.ker.subtype_injective)
  obtain ⟨l,hl⟩ := D.range.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr D.range.subtype_injective)
  let R := r.toContinuousLinearMap
  let L := l.toContinuousLinearMap
  let M := R.prod (L.comp D)
  have hin : M.toLinearMap.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro y hy
    change (R y,L (D y)) = 0 at hy
    let v : D.range := ⟨D y,⟨y,rfl⟩⟩
    have hv : L (D y) = v := LinearMap.congr_fun hl v
    have h0 : D y = 0 := congrArg Subtype.val (hv.symm.trans (congrArg Prod.snd hy))
    let t : D.ker := ⟨y,h0⟩
    have ht : R y = t := LinearMap.congr_fun hr t
    exact congrArg Subtype.val (ht.symm.trans (congrArg Prod.fst hy))
  have he : finrank ℝ E = finrank ℝ (D.ker × D.range) := by
    rw [finrank_prod,add_comm]
    exact D.toLinearMap.finrank_range_add_finrank_ker.symm
  have hi := LinearMap.ker_eq_bot.mp hin
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi
  exact ⟨R,L,(LinearEquiv.ofBijective M.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩

def Factors (G : E → Y) (F : E → Z) (x : E) : Prop :=
  ∃ B : Y → Z, AnalyticAt ℝ B (G x) ∧ F =ᶠ[𝓝 x] B ∘ G

theorem of_kernel {G : E → Y} {F : E → Z} {x : E}
    (hG : AnalyticAt ℝ G x) (hF : AnalyticAt ℝ F x)
    (hr : ∀ᶠ y in 𝓝 x, finrank ℝ (fderiv ℝ G y).range ≤ finrank ℝ (fderiv ℝ G x).range)
    (hk : ∀ᶠ y in 𝓝 x, ∀ v, fderiv ℝ G y v = 0 → fderiv ℝ F y v = 0) :
    Factors G F x := by
  obtain ⟨R,L,e,he⟩ := split (fderiv ℝ G x)
  apply from_chart G F x R L e hG hF _ (hr.and hk)
  erw [← he]
  exact R.hasFDerivAt.prodMk (L.hasFDerivAt.comp x hG.differentiableAt.hasFDerivAt)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ Y] in
theorem Factors.kernel {G : E → Y} {F : E → Z} {x : E} (h : Factors G F x)
    (hG : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ G y) :
    ∀ᶠ y in 𝓝 x, ∀ v, fderiv ℝ G y v = 0 → fderiv ℝ F y v = 0 := by
  letI : CompleteSpace Z := FiniteDimensional.complete ℝ _
  obtain ⟨B,hb,he⟩ := h
  have ht := hG.self_of_nhds.continuousAt.tendsto
  filter_upwards [ht.eventually hb.eventually_analyticAt,he.eventually_nhds,hG] with y hy he' hg
  have hd := (hy.differentiableAt.hasFDerivAt.comp y hg.hasFDerivAt).congr_of_eventuallyEq he'
  intro v hv
  rw [hd.fderiv,ContinuousLinearMap.comp_apply,hv,map_zero]

end ResonantClocks.Factor
