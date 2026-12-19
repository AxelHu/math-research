import ConditionalPowers.OriginalSharpProductSource

/-! A surjective restriction to the cube already gives an absolutely
continuous projected law for every independent scalar factor. -/

noncomputable section
namespace ConditionalPowers.SharpCubeDensity
open Set Function MeasureTheory
open OriginalSharpCarrier OriginalSharpModel OriginalSharpProjection OriginalSharpProductSource

section Euclidean
variable {U Y : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [MeasurableSpace U] [BorelSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  [mY : MeasurableSpace Y] [bY : BorelSpace Y]

/-- Pushforward of Haar measure under a surjective linear map is
absolutely continuous even when the fibres have positive dimension.
Translate a null target by a generic vector, then lift its negative. -/
theorem onto (κ : Measure U) [SigmaFinite κ] [κ.IsAddRightInvariant]
    (P : U →L[ℝ] Y) (hp : Surjective P) : κ.map P ≪ volume := by
  intro N hN
  let S := toMeasurable volume N
  have ms : MeasurableSet S := measurableSet_toMeasurable ..
  have hs : volume S = 0 := (measure_toMeasurable N).trans hN
  have hnull : ∀ᵐ y : Y, y ∉ S := ae_iff.mpr (by simpa using hs)
  have hall : ∀ᵐ x ∂κ, ∀ᵐ y : Y, P x + y ∉ S :=
    ae_of_all _ fun x => (measurePreserving_add_left volume (P x)).quasiMeasurePreserving.ae hnull
  have hswap : ∀ᵐ y : Y, ∀ᵐ x ∂κ, P x + y ∉ S :=
    (Measure.ae_ae_comm (p:=fun x y => P x + y ∉ S)
      (ms.compl.preimage ((P.continuous.measurable.comp measurable_fst).add measurable_snd))).mp hall
  obtain ⟨y,hy⟩ := hswap.exists
  obtain ⟨v,hv⟩ := hp (-y)
  have hback : ∀ᵐ x ∂κ, P (x+v) + y ∉ S :=
    (measurePreserving_add_right κ v).quasiMeasurePreserving.ae hy
  have ha : ∀ᵐ x ∂κ, P x ∉ S := by
    simpa only [map_add,hv,add_assoc,neg_add_cancel,add_zero] using hback
  apply measure_mono_null (subset_toMeasurable volume N)
  rw [Measure.map_apply P.continuous.measurable ms]
  simpa only [not_not,preimage] using ae_iff.mp ha

/-- Independent translations preserve absolute continuity. -/
theorem translate (μ : Measure U) [IsFiniteMeasure μ] (P : U →L[ℝ] Y)
    (hac : μ.map P ≪ volume) (σ : Measure ℝ) [IsFiniteMeasure σ] (v : Y) :
    (μ.prod σ).map (fun z => P z.1 + z.2 • v) ≪ volume := by
  intro N hN
  let S := toMeasurable volume N
  have ms : MeasurableSet S := measurableSet_toMeasurable ..
  have hs : volume S = 0 := (measure_toMeasurable N).trans hN
  let f : U × ℝ → Y := fun z => P z.1 + z.2 • v
  have mf : Measurable f :=
    ((P.continuous.comp continuous_fst).add (continuous_snd.smul continuous_const)).measurable
  apply measure_mono_null (subset_toMeasurable volume N)
  rw [Measure.map_apply mf ms,Measure.prod_apply_symm (mf ms)]
  have hzero (t : ℝ) : μ ((fun x => (x,t)) ⁻¹' (f ⁻¹' S)) = 0 := by
    have ht := measurePreserving_add_right (volume : Measure Y) (t • v)
    have h := hac ((ht.measure_preimage ms.nullMeasurableSet).trans hs)
    rw [Measure.map_apply P.continuous.measurable (ht.measurable ms)] at h
    exact h
  simp_rw [hzero]
  exact lintegral_zero

end Euclidean

theorem cube_ac (a c : ℕ) : OriginalSharpCube.law (a+c) ≪ volume := by
  have heq : (volume : Measure (Fin (a+c) → ℝ)).restrict (OriginalSharpCube.cube (a+c)) =
      OriginalSharpCube.law (a+c) :=
    Measure.restrict_pi_pi (fun _ : Fin (a+c) => (volume : Measure ℝ)) (fun _ => Icc 0 1)
  rw [← heq]
  exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self

/-- No condition on the scalar law beyond finiteness. -/
theorem full {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
    [mY : MeasurableSpace Y] [bY : BorelSpace Y] (a c d : ℕ)
    (σ : Measure ℝ) [IsFiniteMeasure σ] (P : X a c d →L[ℝ] Y)
    (hp : Surjective (P.comp (injectCube a c d).toContinuousLinearMap)) :
    (law a c d σ).map P ≪ volume := by
  let L := P.comp (injectCube a c d).toContinuousLinearMap
  have hac : (boxLaw a c).map L ≪ volume := by
    let Q := L.comp (cubeChart a c).toContinuousLinearMap
    have hQ : Surjective Q := hp.comp (cubeChart a c).surjective
    rw [boxLaw,Measure.map_map L.continuous.measurable (cubeChart a c).continuous.measurable]
    exact ((cube_ac a c).map Q.continuous.measurable).trans
      (onto (volume : Measure (Fin (a+c) → ℝ)) Q hQ)
  have ht := translate (boxLaw a c) L hac σ (P (axis a c d))
  rw [law,Measure.map_map P.continuous.measurable (embed a c d).continuous.measurable]
  have eq : P ∘ embed a c d = fun z => L z.1 + z.2 • P (axis a c d) := by
    funext z
    change P (injectCube a c d z.1 + z.2 • axis a c d) = _
    rw [map_add,map_smul]
    rfl
  rw [eq]
  exact ht

end ConditionalPowers.SharpCubeDensity
