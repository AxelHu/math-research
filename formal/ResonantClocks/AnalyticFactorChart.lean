import ResonantClocks.FibreCoordinates

/-! Analytic factorization in an invertible chart. The map in the
conclusion is analytic on an ambient neighbourhood of the output.
The image of the original map need not be open. -/
noncomputable section
namespace ResonantClocks.Factor
open Set Filter Topology Metric Module
variable {P Q E Y Z : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]

theorem from_chart (G : E → Y) (F : E → Z) (x : E)
    (R : E →L[ℝ] P) (L : Y →L[ℝ] Q) (e : E ≃L[ℝ] P × Q)
    (hG : AnalyticAt ℝ G x) (hF : AnalyticAt ℝ F x)
    (hd : HasFDerivAt (fun y => (R y,L (G y))) e.toContinuousLinearMap x)
    (hk : ∀ᶠ y in 𝓝 x, finrank ℝ (fderiv ℝ G y).range ≤ finrank ℝ Q ∧
      ∀ v, fderiv ℝ G y v = 0 → fderiv ℝ F y v = 0) :
    ∃ B : Y → Z, AnalyticAt ℝ B (G x) ∧ F =ᶠ[𝓝 x] B ∘ G := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ _
  letI : CompleteSpace Y := FiniteDimensional.complete ℝ _
  letI : CompleteSpace Z := FiniteDimensional.complete ℝ _
  letI : CompleteSpace (P × Q) := FiniteDimensional.complete ℝ _
  let H := fun y => (R y,L (G y))
  have ha : AnalyticAt ℝ H x := (R.analyticAt x).prod ((L.analyticAt _).comp hG)
  have hH : ContDiffAt ℝ ⊤ H x := ha.contDiffAt
  let ψ := hH.localInverse hd (by norm_num)
  have hψ : AnalyticAt ℝ ψ (H x) := (hH.to_localInverse hd (by norm_num)).analyticAt
  have hψx : ψ (H x) = x := hH.localInverse_apply_image hd (by norm_num)
  have ht : Tendsto ψ (𝓝 (H x)) (𝓝 x) := by
    simpa only [hψx] using hψ.continuousAt.tendsto
  have hl : ∀ᶠ y in 𝓝 x, ψ (H y) = y :=
    (hH.hasStrictFDerivAt' hd (by norm_num)).eventually_left_inverse
  have hr : ∀ᶠ z in 𝓝 (H x), H (ψ z) = z :=
    (hH.hasStrictFDerivAt' hd (by norm_num)).eventually_right_inverse
  have haF : AnalyticAt ℝ (F ∘ ψ) (H x) := (show AnalyticAt ℝ F (ψ (H x)) by
    rw [hψx]; exact hF).comp hψ
  let j := fun y => (R x,L y)
  have hj : AnalyticAt ℝ j (G x) := analyticAt_const.prod (L.analyticAt _)
  have haF' : AnalyticAt ℝ (F ∘ ψ) (j (G x)) := haF
  refine ⟨(F ∘ ψ) ∘ j,haF'.comp hj,?_⟩
  have hmain : ∀ᶠ z in 𝓝 (H x), DifferentiableAt ℝ (F ∘ ψ) z ∧
      ∀ w : P, fderiv ℝ (F ∘ ψ) z (w,0) = 0 := by
    filter_upwards [hψ.eventually_analyticAt,ht.eventually hG.eventually_analyticAt,
      ht.eventually hF.eventually_analyticAt,ht.eventually hk,hr.eventually_nhds] with z hz hg hf hb he
    let D := fderiv ℝ G (ψ z)
    let A := fderiv ℝ ψ z
    have he' : (fun t => L (G (ψ t))) =ᶠ[𝓝 z] Prod.snd :=
      he.mono fun _ ht' => congrArg Prod.snd ht'
    have hcomp := L.hasFDerivAt.comp z
      (hg.differentiableAt.hasFDerivAt.comp z hz.differentiableAt.hasFDerivAt)
    have hi : L.comp (D.comp A) = ContinuousLinearMap.snd ℝ P Q :=
      (hcomp.congr_of_eventuallyEq he'.symm).unique
        (ContinuousLinearMap.snd ℝ P Q).hasFDerivAt
    have hi' (p : P) (q : Q) : L (D (A (p,q))) = q := by
      exact congrArg (fun W : (P × Q) →L[ℝ] Q => W (p,q)) hi
    have hs : Function.Surjective (L.comp D) := fun q => ⟨A (0,q),hi' 0 q⟩
    have hd' := hf.differentiableAt.hasFDerivAt.comp z hz.differentiableAt.hasFDerivAt
    refine ⟨hd'.differentiableAt,fun w => ?_⟩
    rw [hd'.fderiv]
    exact hb.2 _ (detect D L hs hb.1 (hi' w 0))
  have hc := first_coordinate (p := R x) (q := L (G x)) _ hmain
  filter_upwards [hl,ha.continuousAt.tendsto.eventually hc] with y hy he
  exact (congrArg F hy).symm.trans he

end ResonantClocks.Factor
