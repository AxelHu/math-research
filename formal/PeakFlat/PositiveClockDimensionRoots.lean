import PeakFlat.ClockLargestCellRate
import PeakFlat.ClockSubunitRate
import PeakFlat.InfinityDeficitRoot
import PeakFlat.SubunitRenyiDeficits
import PeakFlat.OrderedDeficitRoots

/-! Exact positive-height roots from a genuine localized clock, using
the already proved upper deficit and the polynomial clock lower.
The clock premise is explicit for these endpoints. -/
noncomputable section
namespace PeakFlat.PositiveClockDimensionRoots
open MeasureTheory Filter Topology Finset Module
open PeakFlat.ActualFourierLaw PeakFlat.ActualFourierLaw PeakFlat.ActualMultifrequencyRenewal
  PeakFlat.ActualLocalPhaseClock PeakFlat.TransitMarkovKernel PeakFlat.PositiveMarkovPowers
  PeakFlat.LocalClockTailError PeakFlat.ClockLargestCellRate PeakFlat.ClockSubunitRate
  PeakFlat.MeshInfinityDimensions PeakFlat.InfinityDeficitRoot PeakFlat.MeshSubunitDimensions
  PeakFlat.MeshRenyiDimensions PeakFlat.RenyiDeficitExact PeakFlat.SubunitRenyiDeficits
  PeakFlat.DeficitRootUpper PeakFlat.OrderedDeficitRoots PeakFlat.ConvolutionEntropy
  PeakFlat.ActualMeshRate
open scoped NNReal ENNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {K I : Type*} [Fintype I] [Fintype K]

theorem clock_infinity_exact_root
    (p : I→ℝ) (A : I→(V→L[ℝ] V)) (b : I→V)
    (ν : Measure V) [IsProbabilityMeasure ν] (hp : ∀ i,0≤p i) (hm : ∑ i,p i=1)
    (hν : ν=∑ i,ENNReal.ofReal (p i) • ν.map (fun x=>A i x+b i))
    (d : I→ℕ) (R : I→Equiv.Perm K) (hd : ∀ i,0<d i) (ω : ℤ→K→V)
    (hω : ∀ n k i,(A i).adjoint (ω n k)=ω (n-d i) (R i k))
    (hDecay : ∀ k,Tendsto (ω · k) atBot (𝓝 0))
    (u : ℤ→K→ℂ) (hu : ∀ n k,‖u n k‖=1) (k : K) (θ : ℝ) (hθ : 0<θ) (hθ₁ : θ≤1)
    {C q M τ growth scale : ℝ} (hC : 0≤C) (hq : 0<q) (hq₁ : q<1)
    (hM : 0≤M) (hτ : 0≤τ) (hτ₁ : τ<1)
    (hLoc : ∀ j s e,‖localPhase d R u ω b j s e-1‖≤C*q^j.natAbs)
    (D : ℕ) (hD : 0<D) (hPos : ∀ i j,0<power (kernel d R p) D i j)
    (hHeight : ∀ n : ℕ,‖fourier ν (ω n k)/u n k-(θ:ℂ)‖≤M*τ^(n/D))
    (π : State K d→ℝ) (hπ : ∀ j,0≤π j) (hπ₁ : ∑ j,π j=1)
    (hπP : ∀ j,∑ i,π i*kernel d R p i j=π j)
    (hGrow : 1<growth) (hScale : 0<scale)
    (hOrbit : ∀ n : ℕ,‖ω (n:ℤ) k‖=scale*growth^n)
    {Q : ℝ≥0} (hSupp : ∀ᵐ x ∂ν,‖x‖≤(Q:ℝ))
    (hUpper : limsup (rootDeficit (upperDimDef ν)) atTop≤θ ∧
      limsup (rootDeficit (lowerDimDef ν)) atTop≤θ) :
    Tendsto (rootDeficit (upperDimDef ν)) atTop (𝓝 θ) ∧
    Tendsto (rootDeficit (lowerDimDef ν)) atTop (𝓝 θ) := by
  obtain ⟨c,hc,H⟩ := clock_largest_cell_deficit_lower
    p A b ν hp hm hν d R hd ω hω hDecay u hu k θ hθ hθ₁ hC hq hq₁ hM hτ hτ₁
    hLoc D hD hPos hHeight π hπ hπ₁ hπP hGrow hScale hOrbit hSupp
  have HH : ∀ᶠ n : ℕ in atTop,c*θ^(n+1)/((n+1:ℕ):ℝ)≤upperDimDef ν n :=
    (tendsto_add_atTop_nat 1).eventually H
  let B := max 1 (finrank ℝ V:ℝ)
  refine ordered_root_exact _ _ hθ hc (le_max_left 1 _) (D:=B) ?_ hUpper.1 hUpper.2 HH
  intro n
  letI : IsProbabilityMeasure (convolutionPower ν (n+1)) := convolutionPower_probability ν (n+1)
  obtain ⟨h₀,h₁,h₂⟩ := infinity_dim_general_bounds (convolutionPower ν (n+1))
    (by positivity : 0≤((n+1:ℕ):ℝ)*(Q:ℝ)) (ae_convolutionPower_norm ν Q hSupp (n+1))
  exact ⟨sub_nonneg.mpr h₂,sub_le_sub_left h₁ _,(sub_le_self _ h₀).trans (le_max_right _ _)⟩

theorem clock_subunit_exact_root
    (p : I→ℝ) (A : I→(V→L[ℝ] V)) (b : I→V)
    (ν : Measure V) [IsProbabilityMeasure ν] (hp : ∀ i,0≤p i) (hm : ∑ i,p i=1)
    (hν : ν=∑ i,ENNReal.ofReal (p i) • ν.map (fun x=>A i x+b i))
    (d : I→ℕ) (R : I→Equiv.Perm K) (hd : ∀ i,0<d i) (ω : ℤ→K→V)
    (hω : ∀ n k i,(A i).adjoint (ω n k)=ω (n-d i) (R i k))
    (hDecay : ∀ k,Tendsto (ω · k) atBot (𝓝 0))
    (u : ℤ→K→ℂ) (hu : ∀ n k,‖u n k‖=1) (k : K) (θ : ℝ) (hθ : 0<θ) (hθ₁ : θ≤1)
    {C q M τ growth scale : ℝ} (hC : 0≤C) (hq : 0<q) (hq₁ : q<1)
    (hM : 0≤M) (hτ : 0≤τ) (hτ₁ : τ<1)
    (hLoc : ∀ j s e,‖localPhase d R u ω b j s e-1‖≤C*q^j.natAbs)
    (D : ℕ) (hD : 0<D) (hPos : ∀ i j,0<power (kernel d R p) D i j)
    (hHeight : ∀ n : ℕ,‖fourier ν (ω n k)/u n k-(θ:ℂ)‖≤M*τ^(n/D))
    (π : State K d→ℝ) (hπ : ∀ j,0≤π j) (hπ₁ : ∑ j,π j=1)
    (hπP : ∀ j,∑ i,π i*kernel d R p i j=π j)
    (hGrow : 1<growth) (hScale : 0<scale)
    (hOrbit : ∀ n : ℕ,‖ω (n:ℤ) k‖=scale*growth^n)
    {Q : ℝ≥0} (hSupp : ∀ᵐ x ∂ν,‖x‖≤(Q:ℝ))
    {order : ℝ} (ho : 0<order) (ho₁ : order<1)
    (hUpper : limsup (rootDeficit (highRenyiDef ν Q order)) atTop≤θ^2 ∧
      limsup (rootDeficit (lowRenyiDef ν Q order)) atTop≤θ^2) :
    Tendsto (rootDeficit (highRenyiDef ν Q order)) atTop (𝓝 (θ^2)) ∧
    Tendsto (rootDeficit (lowRenyiDef ν Q order)) atTop (𝓝 (θ^2)) := by
  obtain ⟨c,hc,H⟩ := clock_subunit_deficit_lower
    p A b ν hp hm hν d R hd ω hω hDecay u hu k θ hθ hθ₁ hC hq hq₁ hM hτ hτ₁
    hLoc D hD hPos hHeight π hπ hπ₁ hπP hGrow hScale hOrbit hSupp ho ho₁
  have HH : ∀ᶠ n : ℕ in atTop,c*(θ^2)^(n+1)/((n+1:ℕ):ℝ)≤highRenyiDef ν Q order n := by
    have J := (tendsto_add_atTop_nat 1).eventually H
    simpa only [Function.comp_def,highRenyiDef,pow_mul] using J
  let B := max 1 (finrank ℝ V:ℝ)
  refine ordered_root_exact _ _ (pow_pos hθ 2) hc (le_max_left 1 _) (D:=B) ?_ hUpper.1 hUpper.2 HH
  intro n
  letI : IsProbabilityMeasure (convolutionPower ν (n+1)) := convolutionPower_probability ν (n+1)
  obtain ⟨h₀,h₁,h₂⟩ := subunit_dim_general_bounds (convolutionPower ν (n+1)) ho ho₁
    (ae_convolutionPower_norm ν Q hSupp (n+1))
  exact ⟨sub_nonneg.mpr h₂,sub_le_sub_left h₁ _,(sub_le_self _ h₀).trans (le_max_right _ _)⟩

#print axioms clock_infinity_exact_root
#print axioms clock_subunit_exact_root
end PeakFlat.PositiveClockDimensionRoots
