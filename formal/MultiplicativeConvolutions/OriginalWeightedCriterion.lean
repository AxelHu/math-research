import MultiplicativeConvolutions.OriginalTheoremOneTwo
import MultiplicativeConvolutions.WeightedGlobalAssembly

/-! Theorem 1.2, including both absolute continuity of the original restricted physical image and a countable, disjoint, almost-everywhere covering by honest unblocked finite-prefix product cylinders with individual L^(1+eta) densities. -/
noncomputable section
namespace MultiplicativeConvolutions.OriginalWeightedCriterion
open MultiplicativeConvolutions.WeightedCriterion MultiplicativeConvolutions.WeightedGlobalAssembly
open MultiplicativeConvolutions.RawCodedDensityCover
open MultiplicativeConvolutions.AnalyticZeroExtension
open Metric Topology
open Matrix
open scoped Matrix
open MultiplicativeConvolutions.OriginalLocalCylinderPartition
open MultiplicativeConvolutions.TrueCylinderResampling
open MultiplicativeConvolutions.CoordinateBallEnergy
open MultiplicativeConvolutions.IntrinsicRetainedCalendar
open scoped ENNReal
open Module
open MultiplicativeConvolutions.AnalyticActualDifferential
open MultiplicativeConvolutions.IntegerGridMarginal
open Topology
open Filter
open MultiplicativeConvolutions.GlobalAnalyticSublevel
open MeasureTheory
open MultiplicativeConvolutions.CompactSubsystemCoding
open scoped Classical
variable {I : Type*} [Fintype I] {m : I→ℕ} [∀ i,NeZero (m i)] {E : I→Set ℝ}
    (C : ∀ i,CodingData (E i) (m i)) (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (b s : ∀ i,Fin (m i)→ℝ) (hC : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
    (u v : ∀ i,Fin (m i)) (huv : ∀ i,u i≠v i) {h : ℕ} (hh : 1<h)

variable [DecidableEq I] {q : ℕ} [NeZero q]
variable [Nonempty I]
include hC in
theorem original_weighted_criterion (hs : ∀ i j,0<abs (s i j) ∧ abs (s i j)<1)
    (hp : ∀ i j,0<μ i {j}) (hn : ∀ i,(rawLaw (C i) (μ i)).support.Nontrivial)
    {Ω : Set (I→ℝ)} (hΩ : IsOpen Ω) (hcΩ : IsPreconnected Ω)
    (F : (I→ℝ)→Fin q→ℝ) (hF : AnalyticOnNhd ℝ F Ω) (hne : Ω.Nonempty)
    (hWeight : Condition hne F (fun i=>lowerDimension (rawLaw (C i) (μ i)))) :
    ((sourceLaw C μ).restrict Ω).map (fun y=>eucl (F y)) ≪volume ∧
    ∃ h : ℕ,1<h ∧ rawAt h (pathLaw μ) (fun w=>eucl (F (point C w))) (point C ⁻¹' Ω) := by
  let G:=Ω.indicator F
  obtain ⟨hm,hGa,hE⟩:=zero_extension hΩ F hF
  have he_rank (U : Submodule ℝ (EuclideanSpace ℝ I)) : maxRank hne G U=maxRank hne F U:=by
    have heq (x) (hx : x∈Ω) : rankAt G x U=rankAt F x U:=by unfold rankAt;rw [show actual G x=actual F x from congrArg transport (hE x hx).2]
    obtain ⟨x,hx,hx'⟩:=rank_attains hne G U
    obtain ⟨y,hy,hy'⟩:=rank_attains hne F U
    apply le_antisymm
    · rw [←hx',heq x hx];exact rank_le_max hne F U hx
    · rw [←hy',←heq y hy];exact rank_le_max hne G U hy
  have hW : Condition hne G (fun i=>lowerDimension (rawLaw (C i) (μ i))):=fun U hu=>by
    rw [he_rank] at hu ⊢;exact hWeight U hu
  obtain ⟨habs,a,ha,hA,h,hh,hblocks⟩:=weighted_main C μ b s hC hs hp hn hΩ hcΩ G hGa hm hne hW
  have heq : (fun y=>eucl (G y))=ᵐ[(sourceLaw C μ).restrict Ω](fun y=>eucl (F y)):=(ae_restrict_mem hΩ.measurableSet).mono (fun y hy=>congrArg eucl (hE y hy).1)
  refine ⟨?_,h,hh,?_⟩
  · rwa [←Measure.map_congr heq]
  · have hraw:=lift_original C μ s hh ha hA (fun i j=>(hs i j).1) G hm Ω hblocks
    exact raw_congr h _ _ _ _ hraw (fun w hw=>congrArg eucl (hE _ hw).1)
end MultiplicativeConvolutions.OriginalWeightedCriterion
