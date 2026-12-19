import PeakFlat.ClockPackingRate
import PeakFlat.OrderedDeficitRoots

/-! The Hausdorff and packing root laws of the true probability
follow from the common positive-clock estimate and the separately
proved Hausdorff deficit upper bound. -/
noncomputable section
namespace PeakFlat.PositiveClockMeasureRoots
open MeasureTheory Measure Filter Topology Set Finset Module
open PeakFlat.ActualMultifrequencyRenewal PeakFlat.ActualLocalPhaseClock
  PeakFlat.TransitMarkovKernel PeakFlat.PositiveMarkovPowers PeakFlat.ActualFourierLaw
  PeakFlat.ConvolutionEntropy PeakFlat.HausdorffRate PeakFlat.DyadicPackingMeasure
  PeakFlat.PackingMeasureComparison PeakFlat.ClockPackingRate PeakFlat.OrderedDeficitRoots
  PeakFlat.DeficitRootUpper PeakFlat.PolynomialDeficitRoot
open scoped ENNReal NNReal
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]
variable {K I : Type*} [Fintype I] [Fintype K]

def lowerPackDef (ν : Measure V) (n : ℕ) : ℝ :=
  (finrank ℝ V:ℝ)-packingLowerDim (convolutionPower ν (n+1))

def upperPackDef (ν : Measure V) (n : ℕ) : ℝ :=
  (finrank ℝ V:ℝ)-packingUpperDim (convolutionPower ν (n+1))

theorem measure_deficit_comparison (ν : Measure V) [IsProbabilityMeasure ν] (n : ℕ) :
    0≤upperPackDef ν n ∧ upperPackDef ν n≤lowerPackDef ν n ∧ lowerPackDef ν n≤lowHausdorffDef ν n ∧
      upperPackDef ν n≤highHausdorffDef ν n ∧ highHausdorffDef ν n≤lowHausdorffDef ν n ∧
      lowHausdorffDef ν n≤finrank ℝ V := by
  let μ := convolutionPower ν (n+1)
  letI : IsProbabilityMeasure μ := convolutionPower_probability ν (n+1)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hausdorff_pack_measure_bounds μ
  obtain ⟨h₀,h₅,_⟩ := hausdorff_dim_bounds μ (s:=0) (fun _ _=>ENNReal.toReal_nonneg)
  exact ⟨sub_nonneg.mpr h₄,sub_le_sub_left h₃ _,sub_le_sub_left h₁ _,sub_le_sub_left h₂ _,
    sub_le_sub_left h₅ _,sub_le_self _ h₀⟩

private theorem root_deficit_mono_of_comparison (f g : ℕ→ℝ) (n : ℕ) (h₀ : 0≤f n) (h₁ : f n≤g n) :
    rootDeficit f n≤rootDeficit g n :=
  Real.rpow_le_rpow h₀ h₁ (inv_nonneg.mpr (by positivity : (0:ℝ)≤((n+1:ℕ):ℝ)))

theorem clock_measure_dimension_exact_roots [Nontrivial V]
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
    (hUpper : limsup (rootDeficit (lowHausdorffDef ν)) atTop≤θ^2) :
    Tendsto (rootDeficit (lowHausdorffDef ν)) atTop (𝓝 (θ^2)) ∧
    Tendsto (rootDeficit (highHausdorffDef ν)) atTop (𝓝 (θ^2)) ∧
    Tendsto (rootDeficit (lowerPackDef ν)) atTop (𝓝 (θ^2)) ∧
    Tendsto (rootDeficit (upperPackDef ν)) atTop (𝓝 (θ^2)) := by
  obtain ⟨c,hc,H⟩ := clock_hausdorff_packing_deficits_lower
    p A b ν hp hm hν d R hd ω hω hDecay u hu k θ hθ hθ₁ hC hq hq₁ hM hτ hτ₁
    hLoc D hD hPos hHeight π hπ hπ₁ hπP hGrow hScale hOrbit hSupp
  have H₀ : ∀ᶠ n : ℕ in atTop,c*(θ^2)^(n+1)/((n+1:ℕ):ℝ)≤upperPackDef ν n :=
    ((tendsto_add_atTop_nat 1).eventually H).mono (fun n h=>by
      simpa only [Function.comp_def,upperPackDef,pow_mul] using h.2)
  have hLo (a : ℝ) (ha : a<θ^2) := root_eventual_lower_div (upperPackDef ν) hc (pow_pos hθ 2) H₀ a ha
  have hUp (a : ℝ) (ha : θ^2<a) :
      ∀ᶠ n : ℕ in atTop,rootDeficit (lowHausdorffDef ν) n<a :=
    eventually_lt_of_limsup_lt (hUpper.trans_lt ha) (bounded_deficit_root _ (le_max_left 1 (finrank ℝ V:ℝ))
      (fun n=>by
        obtain ⟨h₀,h₁,h₂,_,_,h₃⟩ := measure_deficit_comparison ν n
        exact ⟨((h₀.trans h₁).trans h₂),h₃.trans (le_max_right _ _)⟩))
  have hSand (f : ℕ→ℝ) (hF : ∀ n,upperPackDef ν n≤f n ∧ f n≤lowHausdorffDef ν n) :
      Tendsto (rootDeficit f) atTop (𝓝 (θ^2)) := by
    refine tendsto_order.mpr ⟨fun a ha=>(hLo a ha).mono (fun n h=>h.trans_le ?_),
      fun a ha=>(hUp a ha).mono (fun n h=>lt_of_le_of_lt ?_ h)⟩
    · exact root_deficit_mono_of_comparison _ _ n (measure_deficit_comparison ν n).1 (hF n).1
    · exact root_deficit_mono_of_comparison _ _ n ((measure_deficit_comparison ν n).1.trans (hF n).1) (hF n).2
  refine ⟨hSand _ (fun n=>?_ ),hSand _ (fun n=>?_ ),hSand _ (fun n=>?_ ),hSand _ (fun n=>?_ )⟩
  · obtain ⟨_,h₁,h₂,_,_,_⟩ := measure_deficit_comparison ν n
    exact ⟨h₁.trans h₂,le_rfl⟩
  · obtain ⟨_,_,_,h₁,h₂,_⟩ := measure_deficit_comparison ν n
    exact ⟨h₁,h₂⟩
  · obtain ⟨_,h₁,h₂,_,_,_⟩ := measure_deficit_comparison ν n
    exact ⟨h₁,h₂⟩
  · obtain ⟨_,h₁,h₂,_,_,_⟩ := measure_deficit_comparison ν n
    exact ⟨le_rfl,h₁.trans h₂⟩

theorem zero_height_packing_from_hausdorff (ν : Measure V) [IsProbabilityMeasure ν]
    (h : Tendsto (rootDeficit (lowHausdorffDef ν)) atTop (𝓝 0)) :
    Tendsto (rootDeficit (lowerPackDef ν)) atTop (𝓝 0) ∧
    Tendsto (rootDeficit (upperPackDef ν)) atTop (𝓝 0) := by
  refine ⟨squeeze_zero (fun n=>Real.rpow_nonneg ?_ _) (fun n=>?_ ) h,
    squeeze_zero (fun n=>Real.rpow_nonneg ?_ _) (fun n=>?_ ) h⟩
  · obtain ⟨h₀,h₁,_,_,_,_⟩ := measure_deficit_comparison ν n
    exact h₀.trans h₁
  · obtain ⟨h₀,h₁,h₂,_,_,_⟩ := measure_deficit_comparison ν n
    exact root_deficit_mono_of_comparison _ _ n (h₀.trans h₁) h₂
  · exact (measure_deficit_comparison ν n).1
  · obtain ⟨h₀,h₁,h₂,_,_,_⟩ := measure_deficit_comparison ν n
    exact root_deficit_mono_of_comparison _ _ n h₀ (h₁.trans h₂)

#print axioms clock_measure_dimension_exact_roots
#print axioms zero_height_packing_from_hausdorff
end PeakFlat.PositiveClockMeasureRoots
