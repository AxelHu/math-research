import MultiplicativeConvolutions.EuclideanRankTest
import MultiplicativeConvolutions.CompactSeparatedSublevel
import MultiplicativeConvolutions.TubeRankStability
import MultiplicativeConvolutions.SeparatedAnalyticTests
import MultiplicativeConvolutions.CompactUniformAnalyticSublevel

/-! Analytic finite linear combinations have continuous parameter jets.
The compact coefficient family formulation includes every unit sphere
of a fixed finite-dimensional normed space after choosing a basis. -/
noncomputable section
namespace MultiplicativeConvolutions.AnalyticHighPlaneSublevel
open Set Metric Finset MeasureTheory MeasureTheory.Measure
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.CodedPolynomialExclusions
open MultiplicativeConvolutions.GlobalAnalyticSublevel
open MultiplicativeConvolutions.CompactUniformAnalyticSublevel

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]


open MultiplicativeConvolutions.SeparatedAnalyticTests
open MultiplicativeConvolutions.FiniteAnalyticFamilySublevel


open Module
open scoped InnerProductSpace
open MultiplicativeConvolutions.EuclideanRankTest
open MultiplicativeConvolutions.AnalyticRestrictionTest
open MultiplicativeConvolutions.CompactSeparatedSublevel
open MultiplicativeConvolutions.CompactProjectionParameters
open MultiplicativeConvolutions.TubeRankStability
open MultiplicativeConvolutions.CoordinateProjectionParameters
set_option maxHeartbeats 1000000 in
theorem high_plane_sublevel {m : ℕ} [NeZero m]
    (E : I→Set ℝ) (S : ∀ i,CodingData (E i) m)
    (μ : I→Measure (Fin m)) [∀ i,IsProbabilityMeasure (μ i)]
    (hμ : ∀ i,(centeredLaw (S i) (μ i)).support.Infinite)
    (b s : I→Fin m→ℝ) (h : ∀ i j z,((S i).S j).map z=b i j+s i j*z)
    (hs : ∀ i j,0 < |s i j|) {a B : ℝ} (ha : 0<a) (hA : ∀ i j,a≤clockDuration (s i) j)
    (hB0 : 0<B) (hB : ∀ i j,clockDuration (s i) j≤B)
    {Ω K : Set (I→ℝ)} (hΩ : IsOpen Ω) (hpΩ : IsPreconnected Ω)
    (hK : IsCompact K) (hKΩ : K⊆Ω)
    (D : (I→ℝ)→EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ J)
    (hAna : ∀ j i,AnalyticOnNhd ℝ (fun x=>readMatrix (D x) j i) Ω)
    (l : ℕ) (hl : l<Fintype.card I)
    (hHigh : ∀ U : Submodule ℝ (EuclideanSpace ℝ I),l<finrank ℝ U →
      ∃ x∈Ω,l<finrank ℝ (LinearMap.range ((D x).toLinearMap.domRestrict U))) :
    ∃ α C : ℝ,0<α ∧ 0<C ∧ ∀ U : Submodule ℝ (EuclideanSpace ℝ I),l<finrank ℝ U →
      ∀ u,0<u→u<1→
        (Measure.pi (fun i=>rawLaw (S i) (μ i))).real {x∈K | |opTest l ((D x).comp U.starProjection)|≤u}≤C*u^α := by
  let T := family (E:=EuclideanSpace ℝ I) (Fintype.card I) (Fintype.card I-(l+1))
  let f (P : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I) (x : I→ℝ) := opTest l ((D x).comp P)
  have hf : Sep Ω f := by
    have h := separated_restriction Ω l (fun x=>readMatrix (D x)) (fun P : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I=>readMatrix P) hAna
      (fun i j=>(continuous_apply j).comp ((continuous_apply i).comp continuous_readMatrix))
    have he (P : EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I) (x : I→ℝ) :
        f P x=test l ((Matrix.of (readMatrix (D x)))*(Matrix.of (readMatrix P))) := congrArg (test l) (read_comp (D x) P)
    simpa only [←he] using h
  have hnz (P) (hP : P∈T) : ∃ x∈Ω,f P x≠0 := by
    obtain ⟨U,rfl,hU⟩ := (large_family l hl P).mp hP
    obtain ⟨x,hx,hG⟩ := hHigh U hU
    refine ⟨x,hx,fun hz=>?_⟩
    have h := (opTest_zero_iff l _).mp hz
    rw [restriction_rank] at h
    exact hG.not_ge h
  obtain ⟨α,C,hα,hC,H⟩ := sublevel_of_separated E S μ hμ b s h hs ha hA hB0 hB hΩ hpΩ hK hKΩ T (compact_family _ _) f hf hnz
  exact ⟨α,C,hα,hC,fun U hU=>H U.starProjection ((large_family l hl _).mpr ⟨U,rfl,hU⟩)⟩

end MultiplicativeConvolutions.AnalyticHighPlaneSublevel
