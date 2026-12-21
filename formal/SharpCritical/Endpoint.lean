import SharpCritical.Cover
import SharpCritical.Packing
import SharpCritical.Trials
import SharpCritical.Slices

/-! A rank-stratum obstruction expressed directly in terms of the vertical
section estimate, the two-sided source ball estimates, the returning-copy
hypothesis and excess mass on narrow tubes. -/

noncomputable section

namespace SharpCritical

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal NNReal

variable {X U V ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] [HasBesicovitchCovering X]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [BorelSpace U]
  [TopologicalSpace V] [T2Space V] [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  {P : Measure X} [IsFiniteMeasure P] [P.InnerRegularCompactLTTop] [P.OuterRegular]
  {μ : Measure U} {ν : Measure V} [SFinite ν] [IsFiniteMeasureOnCompacts (μ.prod ν)]
  {K E : Set X} {F : X → U × V} {A : X → X →L[ℝ] U} {J : ι → X → U}
  {a b c D H L R t : ℝ} {r : ℕ}

/-- The image of one compact piece has zero product volume. Neither a density
for the full image law nor a disintegration of the original measure is assumed. -/
theorem null_of_vertical_bound
    (hK : IsCompact K) (hF : Measurable F) (hc : ContinuousOn F K)
    (hd : ∀ x ∈ K, HasFDerivAt (Prod.fst ∘ F) (A x) x)
    (hlip : ∀ x ∈ K, ∀ z ∈ K, dist (F z).1 (F x).1 ≤ L * dist z x) (hL : 0 < L)
    (hlo : ∀ x ∈ K, ∀ᶠ h in 𝓝[>] (0 : ℝ), c * h ^ D ≤ P.real (closedBall x h))
    (hhi : ∀ x ∈ K, ∀ᶠ h in 𝓝[>] (0 : ℝ), P.real (closedBall x h) ≤ R * h ^ D)
    (hcl : 0 < c) (hR : 0 < R)
    (hbase : ∀ z (u : ℝ), 0 < u → μ (closedBall z u) ≤ ENNReal.ofReal (b * u ^ r))
    (hvert : VerticalBound ν K F H D r) (hb : 0 < b) (hH : 0 < H)
    (hE : IsCompact E) (hJ : ∀ i, Continuous (J i))
    (hret : ∀ᵐ x ∂P, x ∈ K → Returns P E J A D x)
    (ha : 0 < a) (ht : t < r)
    (hbad : ∃ᶠ δ in 𝓝[>] (0 : ℝ), ∃ i z,
        a * δ ^ t ≤ P.real (E ∩ J i ⁻¹' closedBall z δ)) :
    μ.prod ν (F '' K) = 0 := by
  have hhor := horizontal_of_vertical hc hvert hH.le hb.le hbase
  have hpos := mul_pos hH hb
  have hac := horizontal_reverse_ac hK hF hc hhor hpos hlip hL hlo hcl
  exact null_image hK hF hc hac hd hhi hhor hR hpos.le hE hJ hret ha ht hbad


/-- End-to-end obstruction given the vertical section estimate, the Ahlfors
bounds, a countable table of adaptive orientation tests and a large plane
subsystem. In the conformal application D - r < t is chosen before the maps. -/
theorem null_of_plane_packing
    (hE : IsCompact E) (hK : IsCompact K) (hKE : K ⊆ E)
    (hF : Measurable F) (hc : ContinuousOn F K)
    (hd : ∀ x ∈ K, HasFDerivAt (Prod.fst ∘ F) (A x) x)
    (hlip : ∀ x ∈ K, ∀ z ∈ K, dist (F z).1 (F x).1 ≤ L * dist z x) (hL : 0 < L)
    (hlo : ∀ᶠ h in 𝓝[>] (0 : ℝ), ∀ x ∈ E, c * h ^ D ≤ P.real (E ∩ closedBall x h))
    (hhi : ∀ x ∈ K, ∀ᶠ h in 𝓝[>] (0 : ℝ), P.real (closedBall x h) ≤ R * h ^ D)
    (hcl : 0 < c) (hR : 0 < R)
    (hbase : ∀ z (u : ℝ), 0 < u → μ (closedBall z u) ≤ ENNReal.ofReal (b * u ^ r))
    (hvert : VerticalBound ν K F H D r) (hb : 0 < b) (hH : 0 < H)
    (hJ : ∀ i x y, dist (J i x) (J i y) ≤ dist x y)
    (trials : ReturnTrials P E K J A D)
    (ha : 0 < a) (ht : D - r < t) (hpack : FibrePacking E J t a) :
    μ.prod ν (F '' K) = 0 := by
  have hbad := heavy_tubes_of_packing hE.measurableSet hJ hlo hcl hpack
  have hJc : ∀ i, Continuous (J i) := by
    intro i
    apply Metric.continuous_iff.mpr
    intro x ε hε
    exact ⟨ε, hε, fun _ hy => (hJ i _ _).trans_lt hy⟩
  have hloc : ∀ x ∈ K, ∀ᶠ h in 𝓝[>] (0 : ℝ), c * h ^ D ≤ P.real (closedBall x h) := by
    intro x hx
    filter_upwards [hlo] with h hh
    exact (hh x (hKE hx)).trans (measureReal_mono inter_subset_right)
  exact null_of_vertical_bound hK hF hc hd hlip hL hloc hhi hcl hR hbase hvert hb hH
    hE hJc trials.ae_returns (mul_pos ha hcl) (show D - t < r by linarith) hbad

end SharpCritical
