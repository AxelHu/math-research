import MovingExceptions.TensorJet
import MovingExceptions.Price

/-! Sharp tensor bound including the analytic rank comparison, the
coordinate-plane restriction, and both stationary and moving charges. -/
namespace MovingExceptions

open Module Submodule
variable {ι W K E X : Type*} [Fintype ι]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [Field K] [Algebra ℝ K] [AddCommGroup E] [Module K E] [Module ℝ E]
  [IsScalarTower ℝ K E] [FiniteDimensional K E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

theorem tensor_price (Ω : Set X) (ho : IsOpen Ω) (hc : IsConnected Ω)
    [Algebra (analyticRing Ω) K] [IsFractionRing (analyticRing Ω) K]
    [IsScalarTower ℝ (analyticRing Ω) K]
    {r : ℕ} {M N : ℕ → ℕ} (hs : Antitone M)
    (hn : ∀ i, 2 ≤ N i) (hm : ∀ i, 2 ≤ M i) (hNM : ∀ i < r, N i ≤ M i)
    (g : ∀ i : Fin r, Fin (M i.val) → ℝ → ℝ)
    (hi : ∀ i, LinearIndependent ℝ (g i))
    (ha : ∀ i j, AnalyticOnNhd ℝ (g i j) Set.univ)
    (P : Submodule ℝ W) (e : P ≃ₗ[ℝ] tensorSpace g)
    (y : X → Fin r → ℝ) (hy : AnalyticOnNhd ℝ y Ω) (hopen : (interior (y '' Ω)).Nonempty)
    (D : W →ₗ[ℝ] E) (T : (Fin r → K) →ₗ[K] E)
    (chain : ∀ x : P, D x.val = T (analyticGradient
      ((algebraMap (analyticRing Ω) K).comp (pullAnalytic Ω y hy).toRingHom)
      (e x).val (tensor_analytic g ha _ (e x).property)))
    (a : ι → W) (J : Submodule ℝ (ι → W))
    (vel : ∀ b : J, AdmissibleVelocity K D a b.val)
    (bad : Defect K D a J) {s : ℕ}
    (hv : finrank K (rowSpace K D a) ≤ finrank K T.range)
    (hw : s ≤ finrank K T.range - finrank K (rowSpace K D a) + Fintype.card ι)
    (hk : Fintype.card ι < s) :
    finrank ℝ J + tensorLoss N r (s-1) + 1 ≤
      finrank ℝ (ι → W) + Fintype.card ι := by
  refine moving_codimension _ (tensorLoss_mono hn r) (tensorLoss_step hn r)
    (analytic_constants Ω ho hc) D a J vel bad hv hw hk ?_
  intro U _
  haveI := analytic_domain Ω ho hc
  refine (Nat.add_le_add_right (tensorLoss_le hNM _) _).trans ?_
  exact tensor_jet hs hm g hi ha P e _
    ((IsFractionRing.injective (analyticRing Ω) K).comp (pullAnalytic_injective Ω y hy hopen))
    D T chain U (preRows D U) (fun _ hx => hx)

end MovingExceptions
