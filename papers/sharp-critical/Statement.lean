import SharpCritical

/-! Projection obstruction for one compact rank patch. The vertical
section and geometric data are supplied directly. -/

noncomputable section
open SharpCritical Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal NNReal

namespace SharpCriticalStatements

variable {X U V ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [HasBesicovitchCovering X]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [BorelSpace U]
  [TopologicalSpace V] [T2Space V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  {P : Measure X} [IsFiniteMeasure P] [P.InnerRegularCompactLTTop] [P.OuterRegular]
  {μ : Measure U} {ν : Measure V} [SFinite ν] [IsFiniteMeasureOnCompacts (μ.prod ν)]
  {K E : Set X} {F : X → U × V} {A : X → X →L[ℝ] U} {J : ι → X → U}
  {a b c D H L R t : ℝ} {r : ℕ}

/-- If a projection fibre has dimension t above D-r as witnessed by its
packing counts, then this rank-r patch has null image. -/
example
    (hE : IsCompact E) (hK : IsCompact K) (hKE : K ⊆ E)
    (hF : Measurable F) (hc : ContinuousOn F K)
    (hd : ∀ x ∈ K, HasFDerivAt (Prod.fst ∘ F) (A x) x)
    (hlip : ∀ x ∈ K, ∀ z ∈ K, dist (F z).1 (F x).1 ≤ L * dist z x) (hL : 0 < L)
    (hlo : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x ∈ E, c * h ^ D ≤ P.real (E ∩ closedBall x h))
    (hhi : ∀ x ∈ K, ∀ᶠ h in 𝓝[>] (0 : ℝ), P.real (closedBall x h) ≤ R * h ^ D)
    (hcl : 0 < c) (hR : 0 < R)
    (hbase : ∀ z (u : ℝ), 0 < u → μ (closedBall z u) ≤ ENNReal.ofReal (b * u ^ r))
    (hvert : ∀ x ∈ K, ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ u,
      ν (Prod.mk u ⁻¹' (F '' (K ∩ closedBall x h))) ≤ ENNReal.ofReal (H * h ^ (D - r)))
    (hb : 0 < b) (hH : 0 < H)
    (hJ : ∀ i x y, dist (J i x) (J i y) ≤ dist x y)
    (trials : ReturnTrials P E K J A D)
    (ha : 0 < a) (ht : D - r < t)
    (hpack : ∃ᶠ δ in 𝓝[>] (0 : ℝ), ∃ i z, ∃ S : Finset X,
      a ≤ (S.card : ℝ) * δ ^ t ∧
      (∀ x ∈ S, x ∈ E ∧ J i x = z) ∧
      ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * δ < dist x y) :
    μ.prod ν (F '' K) = 0 :=
  null_of_plane_packing hE hK hKE hF hc hd hlip hL hlo hhi hcl hR
    hbase hvert hb hH hJ trials ha ht hpack

end SharpCriticalStatements
