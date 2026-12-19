import MultiplicativeConvolutions.AnalyticHighPlaneSublevel
import MultiplicativeConvolutions.PadOriginalAlphabets
import MultiplicativeConvolutions.EuclideanRankTest
import MultiplicativeConvolutions.CompactSeparatedSublevel
import MultiplicativeConvolutions.TubeRankStability
import MultiplicativeConvolutions.SeparatedAnalyticTests
import MultiplicativeConvolutions.CompactUniformAnalyticSublevel

/-! Analytic finite linear combinations have continuous parameter jets.
The compact coefficient family formulation includes every unit sphere
of a fixed finite-dimensional normed space after choosing a basis. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalCompactTests
open Set Metric Finset MeasureTheory MeasureTheory.Measure
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.CodedPolynomialExclusions
open MultiplicativeConvolutions.GlobalAnalyticSublevel

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]

open MultiplicativeConvolutions.SeparatedAnalyticTests

open Module
open scoped InnerProductSpace
open MultiplicativeConvolutions.EuclideanRankTest
open MultiplicativeConvolutions.AnalyticRestrictionTest
open MultiplicativeConvolutions.CompactSeparatedSublevel
open MultiplicativeConvolutions.CompactProjectionParameters
open MultiplicativeConvolutions.CoordinateProjectionParameters
open MultiplicativeConvolutions.RelabelOriginalCoding
open MultiplicativeConvolutions.PadOriginalAlphabets
set_option maxHeartbeats 1000000 in
theorem original_compact_tests {m : I→ℕ} [∀ i,NeZero (m i)]
    (E : I→Set ℝ) (S : ∀ i,CodingData (E i) (m i))
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (hμ : ∀ i,(centeredLaw (S i) (μ i)).support.Infinite)
    (b s : ∀ i,Fin (m i)→ℝ) (h : ∀ i j z,((S i).S j).map z=b i j+s i j*z)
    (hs : ∀ i j,0 < |s i j|) {a B : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (hB0 : 0<B) (hB : ∀ i j,clockDuration (s i) j≤B)
    {Ω K : Set (I→ℝ)} (hΩ : IsOpen Ω) (hpΩ : IsPreconnected Ω)
    (hK : IsCompact K) (hKΩ : K⊆Ω)
    (D : (I→ℝ)→EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ J)
    (hAna : ∀ j i,AnalyticOnNhd ℝ (fun x=>readMatrix (D x) j i) Ω)
    (l : ℕ) (T : Set (EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I)) (hT : IsCompact T)
    (hnz : ∀ P∈T,∃ x∈Ω,opTest l ((D x).comp P)≠0) :
    ∃ α C : ℝ,0<α ∧ 0<C ∧ ∀ P∈T,∀ u,0<u→u<1→
      (Measure.pi (fun i=>rawLaw (S i) (μ i))).real {x∈K | |opTest l ((D x).comp P)|≤u}≤C*u^α:=by
  let P (i : I) := relabel (S i) (decode m i)
  let ρ (i : I) := paddedLaw m μ i
  letI (i : I) : IsProbabilityMeasure (ρ i) := inferInstanceAs (IsProbabilityMeasure (paddedLaw m μ i))
  let B' (i : I) (j : Fin (size m)) := b i (decode m i j)
  let S' (i : I) (j : Fin (size m)) := s i (decode m i j)
  have he (i) : rawLaw (P i) (ρ i)=rawLaw (S i) (μ i) := (source_laws m E S μ i).1
  have hc (i) : (centeredLaw (P i) (ρ i)).support.Infinite := by
    rw [show centeredLaw (P i) (ρ i)=centeredLaw (S i) (μ i) from (source_laws m E S μ i).2]
    exact hμ i
  let f (P : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I) (x : I→ℝ) := opTest l ((D x).comp P)
  have hf : Sep Ω f := by
    have h := separated_restriction Ω l (fun x=>readMatrix (D x)) (fun P : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I=>readMatrix P) hAna
      (fun i j=>(continuous_apply j).comp ((continuous_apply i).comp continuous_readMatrix))
    have he (P : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I) (x : I→ℝ) :
        f P x=test l ((Matrix.of (readMatrix (D x)))*(Matrix.of (readMatrix P))) := congrArg (test l) (read_comp (D x) P)
    simpa only [←he] using h
  obtain ⟨α,M,hα,hM,hw⟩:=sublevel_of_separated E P ρ hc B' S' (fun i j=>h i (decode m i j)) (fun i j=>hs i (decode m i j))
    ha (fun i j=>hA i (decode m i j)) hB0 (fun i j=>hB i (decode m i j))
    hΩ hpΩ hK hKΩ T hT f hf hnz
  refine ⟨α,M,hα,hM,?_⟩
  simpa only [he] using hw
end MultiplicativeConvolutions.OriginalCompactTests
