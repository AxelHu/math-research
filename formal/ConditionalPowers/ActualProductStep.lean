import ConditionalPowers.FiniteGaussianSum

/-! The product transition's one-block expectation in the exact
form used by backward iteration on stopped history trees. -/
noncomputable section
namespace ConditionalPowers.ActualProductStep
open MeasureTheory Set Metric Finset NormalizedCopies DyadicEnergy ActualCopyTest FiniteGaussianSum
open scoped ENNReal NNReal RealInnerProductSpace
variable {I J V L : Type*} [Fintype I] [Fintype J] [DecidableEq J] [Fintype L] [Nonempty L]
  [MeasurableSpace I] [MeasurableSingletonClass I]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem actual_product_step
    (q : J→I→ℝ) (hq : ∀ j i,0≤q j i) (hq1 : ∀ j,∑ i,q j i=1)
    (m : ℕ→J→I→V) (n h : ℕ) (prev : J→I) (s : ℝ)
    (b : OrthonormalBasis L ℝ V) (G : Finset J)
    (hJ : 0<(Fintype.card J:ℝ)) (hG : (Fintype.card J:ℝ)/2≤G.card)
    (R κ D M ε : ℝ) (hR : 0≤R) (hκ : 0<κ) (hD : 0<D) (hM : 0<M)
    (hCopies : 4*R*D≤Real.sqrt (Fintype.card J:ℝ))
    (hε : 0<ε) (hεd : ε≤(Module.finrank ℝ V:ℝ)) :
    let d := (Module.finrank ℝ V:ℝ)
    let β := 1/(2*D^2*d)
    let a := (β/4)*ε/d
    let θ := 1-ε/d
    let Z := fun j i=>s • (m (n+h) j i-m n j (prev j))
    let A := Real.exp (Real.pi^2)*((1/(4*κ))^(d/2)+2^(d/2))
    let B := 3^Module.finrank ℝ V * (1+2*M)^Module.finrank ℝ V*A /
      (1-Real.exp (-a*M^2)*2^Module.finrank ℝ V)
    Real.exp (-a*M^2)*2^Module.finrank ℝ V<1 →
    (∀ j i,‖Z j i‖≤D) →
    (∀ ξ : V, ∀ j,∑ i,q j i*⟪ξ,Z j i⟫=0) →
    (∀ ξ : V,‖ξ‖≤R → ∀ j∈G, κ*‖ξ‖^2≤∑ i,q j i*(⟪ξ,Z j i⟫)^2) →
    ∀ (σ : ℝ≥0), 0<σ → (σ:ℝ)^2≤ε/(4*d) →
    Real.exp (-((σ:ℝ)^2/2)*R^2)≤(σ:ℝ)^Module.finrank ℝ V →
    ∀ y : V,
    (∑ w,(∏ j,q j (w j))*Real.exp (-a*‖(s/σ) • (y-normalizedPosition (m (n+h)) w)‖^2)) ≤
      (B^θ*(1+2*d)^(1-θ))*(σ:ℝ)^(d-ε)*Real.exp (-a*‖s • (y-normalizedPosition (m n) prev)‖^2) := by
  dsimp only
  intro hGeo hZ hCent hVar σ hσ hσs hFreq y
  let d := (Module.finrank ℝ V:ℝ)
  let Z := fun j i=>s • (m (n+h) j i-m n j (prev j))
  let β := 1/(2*D^2*d)
  let a := (β/4)*ε/d
  let A := Real.exp (Real.pi^2)*((1/(4*κ))^(d/2)+2^(d/2))
  let B := 3^Module.finrank ℝ V * (1+2*M)^Module.finrank ℝ V*A /
      (1-Real.exp (-a*M^2)*2^Module.finrank ℝ V)
  let θ := 1-ε/d
  have hDen : 0<1-Real.exp (-a*M^2)*2^Module.finrank ℝ V := sub_pos.mpr hGeo
  have hB : 0≤B := by
    dsimp only [B,A]
    exact div_nonneg (by positivity) hDen.le
  have hσ' : 0<(σ:ℝ) := by exact_mod_cast hσ
  let target := s • (y-normalizedPosition (m n) prev)
  let bound := (B^θ*(1+2*d)^(1-θ))*(σ:ℝ)^(d-ε)*Real.exp (-a*‖target‖^2)
  have hBound : 0≤bound := by dsimp only [bound]; positivity
  have H := actual_copy_test q Z hq hq1 b G hJ hG R κ D M ε hR hκ hD hM hZ hCopies
    hCent hVar hε hεd hGeo σ hσ hσs hFreq target
  let f (x : V) := Real.exp (-a*dist target x^2/(σ:ℝ)^2)
  have hF (x : V) : 0≤f x := Real.exp_nonneg _
  have hQ (w : J→I) : 0≤∏ j,q j (w j) := Finset.prod_nonneg (fun j _=>hq j (w j))
  unfold target at H
  change (∫⁻ x,ENNReal.ofReal (f x) ∂atomic (fun w : J→I=>ENNReal.ofReal (∏ j,q j (w j)))
    (normalizedPosition Z))≤ENNReal.ofReal bound at H
  rw [atomic_positive_integral _ hQ _ f hF] at H
  exact (conditional_gaussian_sum q m n h prev hσ' y bound hBound).mpr H

end ConditionalPowers.ActualProductStep
