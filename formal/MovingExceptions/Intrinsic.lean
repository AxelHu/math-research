import MovingExceptions.CoordinatePrice

/-! A convenient specialization for an analytic system on all r
coordinates. The restricted differential is constructed from the actual
partial derivatives. There is no externally supplied chain-rule identity. -/
namespace MovingExceptions
open Module Submodule

variable {ι W K E X : Type*} [Fintype ι] {r : ℕ}

noncomputable def partialMap (A : Submodule ℝ ((Fin r → ℝ) → ℝ))
    (ha : ∀ f ∈ A, AnalyticOnNhd ℝ f Set.univ) (i : Fin r) :
    A →ₗ[ℝ] analyticRing (Set.univ : Set (Fin r → ℝ)) where
  toFun f := analyticPartial f.val (ha _ f.property) i
  map_add' f g := by
    apply Subtype.ext
    funext z
    change gradientRow (f.val+g.val) z i = gradientRow f.val z i + gradientRow g.val z i
    unfold gradientRow
    rw [fderiv_add (ha _ f.property _ trivial).differentiableAt
      (ha _ g.property _ trivial).differentiableAt]
    rfl
  map_smul' t f := by
    apply Subtype.ext
    funext z
    change gradientRow (t • f.val) z i = t • gradientRow f.val z i
    unfold gradientRow
    rw [fderiv_const_smul (ha _ f.property _ trivial).differentiableAt]
    rfl

variable [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [Field K] [Algebra ℝ K] [AddCommGroup E] [Module K E] [Module ℝ E]
  [IsScalarTower ℝ K E] [FiniteDimensional K E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

noncomputable def observationD (Ω : Set X) [Algebra (analyticRing Ω) K]
    [IsScalarTower ℝ (analyticRing Ω) K]
    (A : Submodule ℝ ((Fin r → ℝ) → ℝ))
    (ha : ∀ f ∈ A, AnalyticOnNhd ℝ f Set.univ) (e : W ≃ₗ[ℝ] A)
    (y : X → Fin r → ℝ) (hy : AnalyticOnNhd ℝ y Ω) (T : (Fin r → K) →ₗ[K] E) :
    W →ₗ[ℝ] E :=
  let φ := (IsScalarTower.toAlgHom ℝ (analyticRing Ω) K).comp (pullAnalytic Ω y hy)
  (T.restrictScalars ℝ).comp (LinearMap.pi fun i =>
    φ.toLinearMap.comp ((partialMap A ha i).comp e.toLinearMap))

theorem intrinsic_price (Ω : Set X) (ho : IsOpen Ω) (hc : IsConnected Ω)
    [Algebra (analyticRing Ω) K] [IsFractionRing (analyticRing Ω) K]
    [IsScalarTower ℝ (analyticRing Ω) K]
    (Δ : ℕ → ℕ) (hm : Monotone Δ)
    (A : Submodule ℝ ((Fin r → ℝ) → ℝ)) [FiniteDimensional ℝ A]
    (h : FreezingClosed A) (ha : ∀ f ∈ A, AnalyticOnNhd ℝ f Set.univ)
    (sizes : ∀ (q : ℕ) (c : Fin q ↪ Fin r),
      Δ (r-q) + finrank ℝ (part A (Set.range c)) ≤ finrank ℝ A)
    (e : W ≃ₗ[ℝ] A)
    (y : X → Fin r → ℝ) (hy : AnalyticOnNhd ℝ y Ω) (hopen : (interior (y '' Ω)).Nonempty)
    (T : (Fin r → K) →ₗ[K] E)
    (a : ι → W) (J : Submodule ℝ (ι → W)) {s b : ℕ}
    (bound : ProfileBound Δ s (Fintype.card ι) b) :
    let D := observationD Ω A ha e y hy T
    (∀ u : J, AdmissibleVelocity K D a u.val) → Defect K D a J →
    s ≤ finrank K T.range - finrank K (rowSpace K D a) + Fintype.card ι →
    finrank ℝ J + b ≤ finrank ℝ (ι → W) := by
  intro D vel bad hw
  have hv : rowSpace K D a ≤ T.range := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨_,rfl⟩
  exact coordinate_price Ω ho hc Δ hm A h ha sizes ⊤ (Submodule.topEquiv.trans e)
    y hy hopen D T (fun _ => rfl) a J vel bad (finrank_mono hv) hw bound

end MovingExceptions
