import ConditionalPowers.SharpLocalClock

/-! Full mutual singularity at the star endpoint on the same scalar direction. -/

noncomputable section
namespace ConditionalPowers.SharpStarSingular

open MeasureTheory Set Filter
open scoped ENNReal NNReal
open OriginalSharpGP OriginalSharpModel OriginalMixedStarEdges SharpLocalClock FibreMeasure

/-- A single compact null carrier obstructs every measurable map that is
Lipschitz on countably many pieces. The pieces need not be measurable. -/
def Failure {k : ℕ} (K : Set (Fin k → ℝ)) (ρ : Measure (Fin k → ℝ)) : Prop :=
  ∀ f : (Fin k → ℝ) → (Fin k → ℝ), Measurable f →
    ∀ S : ℕ → Set (Fin k → ℝ), K ⊆ ⋃ n, S n →
      (∀ n, ∃ L : ℝ≥0, LipschitzOnWith L f (K ∩ S n)) →
      volume (f '' K) = 0 ∧ ρ.map f ⟂ₘ volume ∧ ¬ ρ.map f ≪ volume

theorem pieces {k : ℕ} {K : Set (Fin k → ℝ)} {ρ : Measure (Fin k → ℝ)}
    [IsProbabilityMeasure ρ] (nul : volume K = 0) (car : ∀ᵐ z ∂ρ, z ∈ K) :
    Failure K ρ := by
  intro f mf S cov lip
  have z (n : ℕ) : volume (f '' (K ∩ S n)) = 0 := by
    obtain ⟨L,hL⟩ := lip n
    have h := hL.hausdorffMeasure_image_le (d:=(Fintype.card (Fin k) : ℝ)) (by positivity)
    have hn : volume (K ∩ S n) = 0 := measure_mono_null inter_subset_left nul
    rw [hausdorffMeasure_pi_real,hn,mul_zero] at h
    exact nonpos_iff_eq_zero.mp h
  have hz : volume (f '' K) = 0 := by
    apply measure_mono_null _ (measure_iUnion_null z)
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp (cov hx)
    exact mem_iUnion.mpr ⟨n,x,⟨hx,hn⟩,rfl⟩
  let U := toMeasurable volume (f '' K)
  have mu : MeasurableSet U := measurableSet_toMeasurable ..
  have zu : volume U = 0 := (measure_toMeasurable _).trans hz
  have hs : ρ.map f ⟂ₘ volume := by
    refine ⟨Uᶜ,mu.compl,?_,by simpa using zu⟩
    rw [Measure.map_apply mf mu.compl]
    exact ae_iff.mp (show ∀ᵐ x ∂ρ, f x ∈ U from
      car.mono fun _ hx => subset_toMeasurable _ _ (mem_image_of_mem f hx))
  haveI : IsProbabilityMeasure (ρ.map f) := Measure.isProbabilityMeasure_map mf.aemeasurable
  exact ⟨hz,hs,fun ac => (NeZero.ne (ρ.map f))
    (Measure.eq_zero_of_absolutelyContinuous_of_mutuallySingular ac hs)⟩

/-- One scalar direction suffices simultaneously for every arm count,
every mixed edge choice and every tuple of pins. -/
theorem endpoint (v : Circle) (one : OneDirection v) (a : ℕ) :
    let K := OriginalSharpStar.set a (N v)
    let ρ := OriginalSharpStar.m a (sigma v)
    IsCompact K ∧ (∀ᵐ x ∂ρ, x ∈ K) ∧ exactLocal ρ (a+1 : ℕ) ∧
    dimH K = ((a+1 : ℕ) : ℝ≥0∞) ∧ volume K = 0 ∧ Failure K ρ ∧
    ∀ (edge : Fin (a+1) → Edge (E (a+1))) (p : Fin (a+1) → E (a+1)),
      let f := actual edge p ∘ (EuclideanSpace.equiv (Fin (a+1)) ℝ).symm
      volume (f '' K) = 0 ∧ ρ.map f ⟂ₘ volume ∧ ¬ ρ.map f ≪ volume := by
  intro K ρ
  obtain ⟨cp,car⟩ := SharpLocalClock.carried v
  obtain ⟨hc,hf,ed,dim,z,_⟩ :=
    OriginalSharpStar.endpoint a _ _ cp car one.1 (scalar v one)
  have all : Failure K ρ := pieces z hf
  refine ⟨hc,hf,ed,dim,z,all,?_⟩
  intro edge p f
  obtain ⟨L,hl⟩ := OriginalMixedStarEdges.lip edge p
  let e := (EuclideanSpace.equiv (Fin (a+1)) ℝ).symm
  have l := hl.comp e.toContinuousLinearMap.lipschitz
  exact all f l.continuous.measurable (fun _ => univ)
    (fun _ _ => mem_iUnion.mpr ⟨0,mem_univ _⟩)
    (fun _ => ⟨_,l.lipschitzOnWith⟩)

end ConditionalPowers.SharpStarSingular
