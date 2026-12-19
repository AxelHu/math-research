import MovingExceptions.Price
import MovingExceptions.Jet
import MovingExceptions.Analytic

/-! The polynomial codimension from coefficient curves and the chain
rule. Neither the dimensions of the stationary space nor those of the
variation space are assumed. -/
namespace MovingExceptions

open Module MvPolynomial

variable {ι W K E σ X : Type*} [Fintype ι] [Fintype σ]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [Field K] [Algebra ℝ K] [AddCommGroup E] [Module K E] [Module ℝ E]
  [IsScalarTower ℝ K E] [FiniteDimensional K E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem polynomial_price (Ω : Set X) (ho : IsOpen Ω) (hc : IsConnected Ω)
    [Algebra (analyticRing Ω) K] [IsFractionRing (analyticRing Ω) K]
    [IsScalarTower ℝ (analyticRing Ω) K]
    {d o : ℕ} (P : Submodule ℝ W)
    (f : P →ₗ[ℝ] MvPolynomial σ ℝ) (hf : Function.Injective f)
    (hn : count d o (Fintype.card σ) ≤ finrank ℝ P)
    (hp : (o = 1 ∧ ∀ x, (f x).totalDegree ≤ d+1) ∨
          (o = 0 ∧ ∀ x, IsHomogeneous (f x) (d+1)))
    (m : MonomialOrder σ) (φ : MvPolynomial σ ℝ →+* K) (hφ : Function.Injective φ)
    (D : W →ₗ[ℝ] E) (T : (σ → K) →ₗ[K] E)
    (chain : ∀ x : P, D x.val = T (gradAt φ (f x)))
    (a : ι → W) (J : Submodule ℝ (ι → W))
    (vel : ∀ b : J, AdmissibleVelocity K D a b.val)
    (bad : Defect K D a J) {s : ℕ}
    (hv : finrank K (rowSpace K D a) ≤ finrank K T.range)
    (hw : s ≤ finrank K T.range - finrank K (rowSpace K D a) + Fintype.card ι)
    (hk : Fintype.card ι < s) :
    finrank ℝ J + loss d o (Fintype.card σ) (s-1) + 1 ≤
      finrank ℝ (ι → W) + Fintype.card ι := by
  refine moving_codimension _ (loss_mono d o _) (loss_step d o _)
    (analytic_constants Ω ho hc) D a J vel bad hv hw hk ?_
  intro U _
  exact jet_loss P f hf hn hp m φ hφ D T chain U (preRows D U) (fun _ hx => hx)

end MovingExceptions
