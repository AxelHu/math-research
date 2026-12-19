import ProductFibres.ProductPartitions
import ProductFibres.PairKernel

noncomputable section
namespace ProductFibres.IndependentLayers
open MeasureTheory Metric Filter Topology Set
open scoped ENNReal

variable
    {I : Type*} [Fintype I] {X : I → Type*}
    [∀ i, NormedAddCommGroup (X i)] [∀ i, NormedSpace ℝ (X i)]
    [∀ i, FiniteDimensional ℝ (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    {J : I → Type*} [∀ i, Fintype (J i)]
    {F : Type*} [Fintype F] [Nonempty F] {Y : F → Type*}
    [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
    [∀ i, MeasurableSpace (Y i)] [∀ i, BorelSpace (Y i)]
    [∀ i, SecondCountableTopology (Y i)] [∀ i, HasBesicovitchCovering (Y i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (p : ∀ i, J i → ℝ≥0∞) (hp : ∀ i a, 0 < p i a)
    (A : ∀ i, J i → X i ≃L[ℝ] X i) (b : ∀ i, J i → X i)
    (hs : ∀ i, μ i = ∑ a, p i a • (μ i).map (fun z => b i a + A i a z))
    (c : ∀ i, J i → ℝ) (hc : ∀ i a, 0 < c i a) (hc' : ∀ i a, c i a < 1)
    (hA : ∀ i a x, ‖A i a x‖ = c i a * ‖x‖)
    (D : ∀ j, ((∀ i, X i) →L[ℝ] Y j) → ℝ)
    (hex : ∀ j (P : (∀ i, X i) →L[ℝ] Y j), ∀ᵐ z ∂((Measure.pi μ).map P),
      Tendsto (fun r => Real.log (((Measure.pi μ).map P).real (ball z r)) / Real.log r)
        (𝓝[>] 0) (𝓝 (D j P)))
    (hl : ∀ j, LowerSemicontinuous (D j))
    (hdel : ∀ j (v : ℝ) (T : Set ((∀ i, X i) →L[ℝ] Y j)), IsCompact T →
      (∀ P ∈ T, v < D j P) → ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ᶠ R : ℝ in atTop,
        ∀ P ∈ T, ∃ ν : Measure (∀ i, X i), ν ≤ Measure.pi μ ∧
          1 - ν.real univ ≤ C*R^(-a) ∧
          ∀ y, ν.real (P ⁻¹' closedBall y R⁻¹) ≤ C*R^(-v))
    (u : F → ℝ) {S : ∀ j, Set ((∀ i, X i) →L[ℝ] Y j)}
    (hS : ∀ j, IsCompact (S j)) (hD : ∀ j, ∀ P ∈ S j, u j < D j P)

include hp hs hc hc' hA hex hl hdel hS hD

/-- Finite partitions of the logarithmic scale. Observations may have
different targets. The constants precede the scale and the observations.
The retained measure precedes the order, widths and centres. -/
theorem all_partitions :
    ∀ ρ : ℝ, 0 < ρ → ∃ H B a : ℝ, 0 < H ∧ 0 < B ∧ 0 < a ∧ ∀ᶠ R : ℝ in atTop,
      ∀ P : ∀ j, (∀ i, X i) →L[ℝ] Y j, (∀ j, P j ∈ S j) →
      ∃ ξ : Measure (∀ i, X i), ξ ≤ Measure.pi μ ∧ 1 - ξ.real univ ≤ H*R^(-a) ∧
        ∀ (order : F → ℕ) (width : F → ℝ), (∀ j, 0 ≤ width j) →
          ρ ≤ (∑ j, width j) → (∑ j, width j) ≤ 1 →
          ∀ (y : ∀ j, Y j) (r : F → ℝ),
            (∀ j, 0 < width j → r j ≤ R^(-(∑ k, if order k ≤ order j then width k else 0))) →
            ξ.real {x | ∀ j, P j x ∈ closedBall (y j) (r j)} ≤
            B*R^(-(∑ j, width j*u j)) := by
  exact Layers.from_product_laws μ p hp A b hs c hc hc' hA D hex hl hdel u hS hD

/-- For any fixed positive decay exponent M larger than the requested
projection exponents, the same retained measure bounds the pair integral
for every ordering and every partition. -/
theorem all_pair_integrals (M : ℝ) (hM : 0 < M) (hu : ∀ i, u i < M) :
    ∃ H B a : ℝ, 0 < H ∧ 0 < B ∧ 0 < a ∧ ∀ᶠ R : ℝ in atTop,
      ∀ P : ∀ j, (∀ i, X i) →L[ℝ] Y j, (∀ j, P j ∈ S j) →
      ∃ ξ : Measure (∀ i, X i), ξ ≤ Measure.pi μ ∧ 1 - ξ.real univ ≤ H*R^(-a) ∧
        ∀ (order : F → ℕ) (width : F → ℝ), (∀ j, 0 ≤ width j) → (∑ j, width j) = 1 →
          (∫⁻ z, ∫⁻ x, ENNReal.ofReal
            (R*(1 + ∑ j, R^(∑ k, if order k ≤ order j then width k else 0) *
              dist (P j x) (P j z))^(-M)) ∂ξ ∂ξ) ≤
            ENNReal.ofReal (B*R^(1-(∑ j, width j*u j))) := by
  let d := max 0 (Finset.univ.sup' Finset.univ_nonempty u)
  have hd : d < M := max_lt hM ((Finset.sup'_lt_iff _).mpr fun i _ => hu i)
  obtain ⟨q,hq,hq'⟩ := exists_between hd
  have hpos : 0 < q := (le_max_left ..).trans_lt hq
  let ρ := 1-d/q
  have hρ : 0 < ρ := sub_pos.mpr ((div_lt_one hpos).mpr hq)
  have hq₀ : ∀ i, u i ≤ (1-ρ)*q := by
    intro i
    have he : (1-ρ)*q = d := by rw [show 1-ρ = d/q by unfold ρ; ring,div_mul_cancel₀ _ hpos.ne']
    rw [he]
    exact (Finset.le_sup' u (Finset.mem_univ i)).trans (le_max_right ..)
  have hh := Layers.from_product_laws μ p hp A b hs c hc hc' hA D hex hl hdel u hS hD ρ hρ
  obtain ⟨H,B,a,hH,hB,ha,hg⟩ := hh.pair_kernel hρ.le
  refine ⟨H,B*Layers.dyadicCost q M,a,hH,mul_pos hB (Layers.dyadicCost_pos hq'),ha,?_⟩
  filter_upwards [hg] with R hR
  intro P hP
  obtain ⟨ξ,hξ,hloss,hk⟩ := hR P hP
  exact ⟨ξ,hξ,hloss,fun order width hw hs' => hk order width hw hs' q M hpos.le hq₀ hq'⟩

#print axioms all_partitions
#print axioms all_pair_integrals

end ProductFibres.IndependentLayers
