import MultiplicativeConvolutions.AnnularFourierEndpoint
import MultiplicativeConvolutions.PadOriginalAlphabets
import MultiplicativeConvolutions.OriginalSourceSupport

/-! Original arm alphabets may differ in the annular estimate and the required infinite centered supports follow from nonpointness and positive source letter weights. -/
noncomputable section
namespace MultiplicativeConvolutions.HeterogeneousAnnularDecay
open MultiplicativeConvolutions.AnnularFourierEndpoint
open MultiplicativeConvolutions.RelabelOriginalCoding
open MultiplicativeConvolutions.PadOriginalAlphabets
open MultiplicativeConvolutions.OriginalSourceSupport
open Set Metric Finset Matrix MeasureTheory MeasureTheory.Measure
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.CodedPolynomialExclusions
open MultiplicativeConvolutions.GlobalAnalyticSublevel
open MultiplicativeConvolutions.ActualDifferentialRows
open MultiplicativeConvolutions.DifferentialTransversality
open MultiplicativeConvolutions.CompactDifferentialBounds
open MultiplicativeConvolutions.CalendarFourierContinuity
open MultiplicativeConvolutions.SparseExceptionalAllArms
open MultiplicativeConvolutions.SparseFourierBoxes
open MultiplicativeConvolutions.SlicedAnnularFourier
open MultiplicativeConvolutions.ProbabilityBadSlices
open MultiplicativeConvolutions.ActualSparseSpectrum
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.AnnularEventMeasurability
open scoped Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]


variable [Nonempty I] {m : I→ℕ} [∀ i,NeZero (m i)] {q : ℕ}

theorem original_annular
    (E : I→Set ℝ) (S : ∀ i,CodingData (E i) (m i))
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (hw : ∀ i j,0<μ i {j}) (hn : ∀ i,(rawLaw (S i) (μ i)).support.Nontrivial)
    (b s : ∀ i,Fin (m i)→ℝ) (h : ∀ i j z,((S i).S j).map z=b i j+s i j*z)
    (hs : ∀ i j,0 < abs (s i j) ∧ abs (s i j)<1) {a B : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (hB0 : 0<B) (hB : ∀ i j,clockDuration (s i) j≤B)
    {Ω K : Set (I→ℝ)} (hΩ : IsOpen Ω) (hpΩ : IsPreconnected Ω)
    (hK : IsCompact K) (hKΩ : K⊆Ω)
    (F : (I→ℝ)→(Fin q→ℝ)) (hF : AnalyticOnNhd ℝ F Ω)
    (hrank : ∀ v : I→ℝ,‖v‖=1 → ∃ z∈Ω,∀ y : Fin q→ℝ,∃ x, v ⬝ᵥ x=0 ∧ fderiv ℝ F z x=y)
    (hFull : ∀ x∈K,LinearIndependent ℝ (differentialMatrix F x).row)
    (r : I→ℕ) (ν : ∀ i,Measure (Fin (r i))) [∀ i,IsProbabilityMeasure (ν i)]
    (s' : ∀ i,Fin (r i)→ℝ) (hs' : ∀ i j,0 < |s' i j|)
    {a' b' : ℝ} (ha' : 0<a') (hA' : ∀ i j,a'≤clockDuration (s' i) j)
    (hb' : 0≤b') (hB' : ∀ i j,clockDuration (s' i) j≤b')
    (Δ : I→ℝ) (hΔ : ∀ i,Δ i≠0) (G : ∀ i,Set (Fin (r i)))
    (hG : ∀ i,(ν i).real (G i)ᶜ<1)
    {a₀ A₁ D : ℝ} (ha₀ : 0<a₀) (hD : 0<D) :
    ∃ δ c C R₀ : ℝ,0<δ ∧ 0<c ∧ 0<C ∧ 1≤R₀ ∧ ∀ R≥R₀,
      ∀ L : (I→ℝ)≃L[ℝ](I→ℝ), ‖L.toContinuousLinearMap‖≤D →
        ‖L.symm.toContinuousLinearMap‖≤D →
      ((Measure.pi (fun i=>law (ν i))).prod (Measure.pi (fun i=>rawLaw (S i) (μ i)))).real
        (annularEvent s' Δ G K (differentialMatrix F) L (a₀*R) (A₁*R) (R^(-δ)))≤C*R^(-c) := by
  let P (i : I) := relabel (S i) (decode m i)
  let ρ (i : I) := paddedLaw m μ i
  letI (i : I) : IsProbabilityMeasure (ρ i) := inferInstanceAs (IsProbabilityMeasure (paddedLaw m μ i))
  let b₀ (i : I) (j : Fin (size m)) := b i (decode m i j)
  let s₀ (i : I) (j : Fin (size m)) := s i (decode m i j)
  have he (i) : rawLaw (P i) (ρ i)=rawLaw (S i) (μ i) := (source_laws m E S μ i).1
  have hc (i) : (centeredLaw (P i) (ρ i)).support.Infinite := by
    rw [show centeredLaw (P i) (ρ i)=centeredLaw (S i) (μ i) from (source_laws m E S μ i).2]
    exact centered_infinite_of_original (S i) (μ i) (b i) (s i) (h i) (hw i) (hs i) (hn i)
  have h₀ := annular_sparse_fourier_decay E P ρ hc b₀ s₀ (fun i j=>h i (decode m i j)) (fun i j=>(hs i (decode m i j)).1)
    ha (fun i j=>hA i (decode m i j)) hB0 (fun i j=>hB i (decode m i j)) hΩ hpΩ hK hKΩ F hF hrank hFull
    r ν s' hs' ha' hA' hb' hB' Δ hΔ G hG (A₁:=A₁) ha₀ hD
  simpa only [he] using h₀
end MultiplicativeConvolutions.HeterogeneousAnnularDecay
