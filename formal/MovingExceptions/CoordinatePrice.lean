import MovingExceptions.AnalyticRank
import MovingExceptions.CoordinateSections
import MovingExceptions.Jet
import MovingExceptions.Profile

/-! The loss is computed from dimensions after fixing coordinates.
The argument imposes no concavity or symmetry on these dimensions. -/
namespace MovingExceptions
open Module Submodule

variable {ι W K E X : Type*} [Fintype ι]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [Field K] [Algebra ℝ K] [AddCommGroup E] [Module K E] [Module ℝ E]
  [IsScalarTower ℝ K E] [FiniteDimensional K E]
  [NormedAddCommGroup X] [NormedSpace ℝ X] {r : ℕ}

omit [Algebra ℝ K] [IsScalarTower ℝ K E] in
theorem coordinate_jet (Δ : ℕ → ℕ) (hm : Monotone Δ)
    (A : Submodule ℝ ((Fin r → ℝ) → ℝ)) [FiniteDimensional ℝ A]
    (h : FreezingClosed A) (ha : ∀ f ∈ A, AnalyticOnNhd ℝ f Set.univ)
    (sizes : ∀ (q : ℕ) (c : Fin q ↪ Fin r),
      Δ (r-q) + finrank ℝ (part A (Set.range c)) ≤ finrank ℝ A)
    (P : Submodule ℝ W) (e : P ≃ₗ[ℝ] A)
    (φ : analyticRing (Set.univ : Set (Fin r → ℝ)) →+* K)
    (hφ : Function.Injective φ) (D : W →ₗ[ℝ] E) (T : (Fin r → K) →ₗ[K] E)
    (chain : ∀ x : P, D x.val = T (analyticGradient φ (e x).val (ha _ (e x).property)))
    (U : Submodule K E) (Z : Submodule ℝ W) (hz : ∀ x ∈ Z, D x ∈ U) :
    Δ (finrank K T.range - finrank K U) + finrank ℝ Z ≤ finrank ℝ W := by
  let f := A.subtype.comp e.toLinearMap
  have hf : Function.Injective f := A.subtype_injective.comp e.injective
  let V := (Z.comap P.subtype).map f
  have hv : V ≤ A := by
    intro p hp
    obtain ⟨x,_,rfl⟩ := mem_map.mp hp
    exact (e x).property
  have hpa : ∀ p ∈ (V : Set _), AnalyticOnNhd ℝ p Set.univ := fun _ hp => ha _ (hv hp)
  have hgrad (p) (hp : p ∈ (V : Set _)) :
      analyticGradient φ p (hpa p hp) ∈ U.comap T := by
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hp
    rw [mem_comap]
    exact (chain x) ▸ hz x.val hx
  obtain ⟨q,a,c,hq,hc⟩ := plane_dimension h ha V hv
  have hr := analytic_rank φ hφ V hpa (U.comap T) hgrad a
  have hq' : q ≤ r - (finrank K T.range - finrank K U) := by
    rw [hq]
    simpa using hr.trans (preimage_dimension T U)
  have ht : finrank K T.range ≤ r := by
    simpa using T.finrank_range_le
  have hbound := hm (show finrank K T.range - finrank K U ≤ r-q by omega)
  have hsize := sizes q c
  have hcost := slice_loss P Z f hf e.finrank_eq.ge hc
  omega

theorem coordinate_price (Ω : Set X) (ho : IsOpen Ω) (hc : IsConnected Ω)
    [Algebra (analyticRing Ω) K] [IsFractionRing (analyticRing Ω) K]
    [IsScalarTower ℝ (analyticRing Ω) K]
    (Δ : ℕ → ℕ) (hm : Monotone Δ)
    (A : Submodule ℝ ((Fin r → ℝ) → ℝ)) [FiniteDimensional ℝ A]
    (h : FreezingClosed A) (ha : ∀ f ∈ A, AnalyticOnNhd ℝ f Set.univ)
    (sizes : ∀ (q : ℕ) (c : Fin q ↪ Fin r),
      Δ (r-q) + finrank ℝ (part A (Set.range c)) ≤ finrank ℝ A)
    (P : Submodule ℝ W) (e : P ≃ₗ[ℝ] A)
    (y : X → Fin r → ℝ) (hy : AnalyticOnNhd ℝ y Ω) (hopen : (interior (y '' Ω)).Nonempty)
    (D : W →ₗ[ℝ] E) (T : (Fin r → K) →ₗ[K] E)
    (chain : ∀ x : P, D x.val = T (analyticGradient
      ((algebraMap (analyticRing Ω) K).comp (pullAnalytic Ω y hy).toRingHom)
      (e x).val (ha _ (e x).property)))
    (a : ι → W) (J : Submodule ℝ (ι → W))
    (vel : ∀ b : J, AdmissibleVelocity K D a b.val)
    (bad : Defect K D a J) {s b : ℕ}
    (hv : finrank K (rowSpace K D a) ≤ finrank K T.range)
    (hw : s ≤ finrank K T.range - finrank K (rowSpace K D a) + Fintype.card ι)
    (bound : ProfileBound Δ s (Fintype.card ι) b) :
    finrank ℝ J + b ≤ finrank ℝ (ι → W) := by
  refine profile_codimension Δ hm (analytic_constants Ω ho hc) D a J vel bad hv hw bound ?_
  intro U _
  haveI := analytic_domain Ω ho hc
  exact coordinate_jet Δ hm A h ha sizes P e _
    ((IsFractionRing.injective (analyticRing Ω) K).comp (pullAnalytic_injective Ω y hy hopen))
    D T chain U (preRows D U) (fun _ hx => hx)

end MovingExceptions
