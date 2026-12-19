import MultiplicativeConvolutions.SeparatedAnalyticTests
import MultiplicativeConvolutions.CompactUniformAnalyticSublevel

/-! Analytic finite linear combinations have continuous parameter jets.
The compact coefficient family formulation includes every unit sphere
of a fixed finite-dimensional normed space after choosing a basis. -/
noncomputable section
namespace MultiplicativeConvolutions.CompactSeparatedSublevel
open Set Metric Finset MeasureTheory MeasureTheory.Measure
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.CodedPolynomialExclusions
open MultiplicativeConvolutions.GlobalAnalyticSublevel
open MultiplicativeConvolutions.CompactUniformAnalyticSublevel

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]


open MultiplicativeConvolutions.SeparatedAnalyticTests
open MultiplicativeConvolutions.FiniteAnalyticFamilySublevel
variable {P : Type*} [TopologicalSpace P]
theorem sublevel_of_separated {m : ℕ} [NeZero m]
    (E : I→Set ℝ) (S : ∀ i,CodingData (E i) m)
    (μ : I→Measure (Fin m)) [∀ i,IsProbabilityMeasure (μ i)]
    (hμ : ∀ i,(centeredLaw (S i) (μ i)).support.Infinite)
    (b s : I→Fin m→ℝ) (h : ∀ i j z,((S i).S j).map z=b i j+s i j*z)
    (hs : ∀ i j,0 < |s i j|) {a B : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (hB0 : 0<B) (hB : ∀ i j,clockDuration (s i) j≤B)
    {Ω K : Set (I→ℝ)} (hΩ : IsOpen Ω) (hpΩ : IsPreconnected Ω)
    (hK : IsCompact K) (hKΩ : K⊆Ω)
    (T : Set P) (hT : IsCompact T) (f : P→(I→ℝ)→ℝ) (hSep : Sep Ω f)
    (hNZ : ∀ t∈T,∃ x∈Ω,f t x≠0) :
    ∃ α C : ℝ,0<α ∧ 0<C ∧ ∀ t∈T,∀ u,0<u → u<1 →
      (Measure.pi (fun i=>rawLaw (S i) (μ i))).real {x∈K | |f t x|≤u}≤C*u^α := by
  obtain ⟨J,inst,c,g,hc,hg,he⟩ := hSep
  let coeff (t : P) (j : J) := c j t
  have hcoeff : Continuous coeff := continuous_pi hc
  have heq (t : P) : f t=linearFamily g (coeff t) := funext (he t)
  have hnz : ∀ c₀∈coeff '' T,∃ x∈Ω,linearFamily g c₀ x≠0 := by
    rintro _ ⟨t,ht,rfl⟩
    simpa only [←heq] using hNZ t ht
  obtain ⟨α,C,hα,hC,H⟩ := finite_analytic_family_sublevel E S μ hμ b s h hs ha hA hB0 hB hΩ hpΩ hK hKΩ
    g hg (hT.image hcoeff) hnz
  refine ⟨α,C,hα,hC,fun t ht u hu hu₁=>?_⟩
  simpa only [←heq] using H (coeff t) ⟨t,ht,rfl⟩ u hu hu₁

end MultiplicativeConvolutions.CompactSeparatedSublevel
