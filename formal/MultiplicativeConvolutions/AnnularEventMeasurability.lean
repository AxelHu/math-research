import MultiplicativeConvolutions.CalendarFourierContinuity
import MultiplicativeConvolutions.CompactDifferentialBounds
import MultiplicativeConvolutions.SlicedAnnularFourier
import MultiplicativeConvolutions.ProbabilityBadSlices

/-! The original independent input/calendar annular Fourier estimate.
The tiny spectral sets are covered before normalizing and applying
row-space transversality, and the measurable exceptional event is
then integrated using its calendar slices. -/
noncomputable section
set_option maxHeartbeats 450000
namespace MultiplicativeConvolutions.AnnularEventMeasurability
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
open scoped Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]

def calWeights {r : I→ℕ} (s : ∀ i,Fin (r i)→ℝ) (Δ : I→ℝ) (G : ∀ i,Set (Fin (r i)))
    (ω : ∀ i,ℕ→Fin (r i)) (i : I) : ℕ→ℝ :=
  sparseWeights (s i) (ω i) (Δ i) {j | ω i j∈G i}

def annularEvent {r : I→ℕ} {q : ℕ} (s : ∀ i,Fin (r i)→ℝ) (Δ : I→ℝ) (G : ∀ i,Set (Fin (r i)))
    (K : Set (I→ℝ)) (A : (I→ℝ)→Matrix (Fin q) I ℝ) (L : (I→ℝ)≃L[ℝ](I→ℝ))
    (l h T : ℝ) : Set ((∀ i,ℕ→Fin (r i))×(I→ℝ)) :=
  {p | p.2∈K ∧ ∃ ξ : Fin q→ℝ, l≤‖ξ‖ ∧ ‖ξ‖≤h ∧
    T<‖productSparseFourier (calWeights s Δ G p.1) (L (ξ ᵥ* A p.2))‖}

omit [DecidableEq I] in
theorem measurable_annularEvent {r : I→ℕ} {q : ℕ}
    (s : ∀ i,Fin (r i)→ℝ) (hs : ∀ i j,0 < |s i j|)
    {a : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (Δ : I→ℝ) (G : ∀ i,Set (Fin (r i)))
    {Ω K : Set (I→ℝ)} (hΩ : IsOpen Ω) (hK : IsClosed K) (hKΩ : K⊆Ω)
    (A : (I→ℝ)→Matrix (Fin q) I ℝ) (hC : ∀ i j, ContinuousOn (fun x=>A x i j) Ω)
    (L : (I→ℝ)≃L[ℝ](I→ℝ)) (l h T : ℝ) :
    MeasurableSet (annularEvent s Δ G K A L l h T) := by
  let Y := (∀ i,ℕ→Fin (r i))×(I→ℝ)
  let U : Set Y := Set.univ ×ˢ Ω
  have hU : IsOpen U := isOpen_univ.prod hΩ
  let F (ξ : Fin q→ℝ) (p : Y) := ‖productSparseFourier (calWeights s Δ G p.1) (L (ξ ᵥ* A p.2))‖
  have hFu (ξ : Fin q→ℝ) : ContinuousOn (F ξ) U := by
    have h1 : ContinuousOn (fun p : Y=>ξ ᵥ* A p.2) U :=
      (continuousOn_matrix_vecMul A hC).comp
        (continuousOn_snd.prodMk continuousOn_const) (fun p hp=>⟨hp.2,Set.mem_univ _⟩)
    let V₁ (p : Y) : I→ℝ := L (ξ ᵥ* A p.2)
    have hV₁ : ContinuousOn V₁ U := L.continuous.comp_continuousOn h1
    let P (p : Y) : Y := (p.1,V₁ p)
    have hP : ContinuousOn P U := (continuous_fst : Continuous (Prod.fst : Y→_)).continuousOn.prodMk hV₁
    let f₀ (p : Y) := ‖productSparseFourier (calWeights s Δ G p.1) p.2‖
    have hf₀ : Continuous f₀ := (continuous_product_calendar_fourier r s hs ha hA Δ G).norm
    change ContinuousOn (f₀ ∘ P) U
    exact hf₀.comp_continuousOn hP
  let V := {ξ : Fin q→ℝ | l≤‖ξ‖ ∧ ‖ξ‖≤h}
  let E₀ := ⋃ ξ : V,U ∩ (F ξ.1) ⁻¹' Set.Ioi T
  have hE₀ : IsOpen E₀ := isOpen_iUnion (fun ξ=>(hFu ξ.1).isOpen_inter_preimage hU isOpen_Ioi)
  have hEq : annularEvent s Δ G K A L l h T = (Set.univ ×ˢ K)∩E₀ := by
    ext p
    constructor
    · rintro ⟨hp,ξ,hξ,hξ',hTest⟩
      exact ⟨⟨Set.mem_univ _,hp⟩,Set.mem_iUnion.mpr ⟨⟨ξ,hξ,hξ'⟩,⟨Set.mem_univ _,hKΩ hp⟩,hTest⟩⟩
    · rintro ⟨hp,hp'⟩
      obtain ⟨ξ,_,hTest⟩ := Set.mem_iUnion.mp hp'
      exact ⟨hp.2,ξ.1,ξ.2.1,ξ.2.2,hTest⟩
  rw [hEq]
  exact (isClosed_univ.prod hK).measurableSet.inter hE₀.measurableSet


end MultiplicativeConvolutions.AnnularEventMeasurability
