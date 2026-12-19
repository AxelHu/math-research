import MultiplicativeConvolutions.LocalNaturalEntropy
import MultiplicativeConvolutions.CompactReadoutBudget
import MultiplicativeConvolutions.CompactWitnessDichotomy
import MultiplicativeConvolutions.OriginalCompactTests

/-! Compact rank/entropy dichotomy on all actual Euclidean planes. The coordinate matrix of 1 minus a projection is the orthogonal-complement readout. A single finite collection of entropy neighbourhoods bounds every rank-deficient parameter; only the complementary compact family is sent to the analytic sublevel theorem. -/
noncomputable section
namespace MultiplicativeConvolutions.ProjectionWitnessFamilies
open MultiplicativeConvolutions.LocalNaturalEntropy MultiplicativeConvolutions.CompactReadoutBudget
open MultiplicativeConvolutions.CompactWitnessDichotomy
open MultiplicativeConvolutions.CoordinateProjectionParameters
open MultiplicativeConvolutions.CompactProjectionParameters MultiplicativeConvolutions.EuclideanRankTest
open MultiplicativeConvolutions.AnalyticRestrictionTest
open Filter MeasureTheory Set Topology ProbabilityTheory
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.SignedClockGroup
open scoped Classical ENNReal BigOperators BoundedContinuousFunction

variable {I J : Type*} [Fintype I] [Fintype J] {m : I→ℕ} {E : I→Set ℝ}
    {V : I→Type*} [∀ i,MeasurableSpace (V i)] [∀ i,MeasurableSingletonClass (V i)] [∀ i,Fintype (V i)]
    [∀ i,NeZero (m i)] (C : ∀ i,CodingData (E i) (m i)) (B : ℕ)
    (μ : ∀ i,Measure (Fin (m i))) [∀ i,IsProbabilityMeasure (μ i)]
    (g : ∀ i,Fin (m i)→V i) (s : ∀ i,Fin (m i)→ℝ) (hs₀ : ∀ i j,0 < |s i j|)
    (e σ : ∀ i,V i→ℝ) (hde : ∀ i j,clockDuration (s i) j=e i (g i j))
    (hs : ∀ i j,s i j=σ i (g i j)) {δ : ℝ} (hδ : 0<δ)
    (hD : ∀ i j,δ≤clockDuration (s i) j) (hE : ∀ i l,δ≤e i l)
    (b : ∀ i,Fin (m i)→ℝ) (hMaps : ∀ i j z,((C i).S j).map z=b i j+s i j*z)
    (maxLetter : ∀ i,Fin (m i)) (hMax : ∀ i j,clockDuration (s i) j≤clockDuration (s i) (maxLetter i))
    (p : ∀ i,Fin (m i)→ℝ) (hp : ∀ i j,0<p i j) (hp1 : ∀ i,∑ j,p i j=1)
    (hμ : ∀ i j,μ i {j}=ENNReal.ofReal (p i j)) (H : Measure (clockGroup s)) [H.IsAddHaarMeasure]
    {W : ℝ} (hW : ∀ i j,clockDuration (s i) j≤W)

open MultiplicativeConvolutions.IntrinsicPrefixRate

open MultiplicativeConvolutions.StrictPrefixExtraPrecision

open MultiplicativeConvolutions.OriginalAffineExtraPrecision

variable {Y : Type*}
set_option maxHeartbeats 800000 in
include hMaps hs₀ hde hs hδ hD hE hp hp1 hμ hW in
theorem split (Ω : Set Y) (D : Y→EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ J)
    (l : ℕ) (u : ℝ) (hu : 0≤u) (hRate : ∀ U : Submodule ℝ (EuclideanSpace ℝ I),
      (∀ x∈Ω,opTest l ((D x).comp U.starProjection)=0) →
      u < intrinsic C μ g s e hδ hE p H (readMatrix Uᗮ.starProjection)) :
    ∃ K : Set (EuclideanSpace ℝ I→L[ℝ]EuclideanSpace ℝ I),IsCompact K ∧
      (∀ P∈K,∃ x∈Ω,opTest l ((D x).comp P)≠0) ∧
      ∃ M : ℝ,∀ U : Submodule ℝ (EuclideanSpace ℝ I),U.starProjection∉K→∀ n : ℕ,
        u*n-M≤originalJn C μ g s e hδ hE p H (readMatrix Uᗮ.starProjection) 0 n:=by
  let E:=EuclideanSpace ℝ I
  let T:=allProj I
  let R (P : E→L[ℝ]E):=readMatrix (1-P)
  have hR : Continuous R:=continuous_readMatrix.comp (continuous_const.sub continuous_id)
  let Jn (n : ℕ) (P : E→L[ℝ]E):=originalJn C μ g s e hδ hE p H (R P) 0 n
  have hT : IsCompact T:=all_compact
  obtain ⟨B,hB⟩:=compact_budget C (R '' T) (hT.image hR)
  let f (P : E→L[ℝ]E) (x : Y):=opTest l ((D x).comp P)
  have hf (x : Y) : Continuous (fun P=>f P x):=((test_smooth (I:=I) (J:=J) l).continuous.comp continuous_readMatrix).comp (continuous_const.clm_comp continuous_id)
  obtain ⟨K,hK,_,hNZ,M,hM⟩:=separate T hT f hf Ω Jn u (fun P hP hz=>by
    obtain ⟨U,_,he⟩:=isStarProjection_iff_eq_starProjection.mp hP.1
    have heR : R P=readMatrix Uᗮ.starProjection:=by rw [he,Submodule.starProjection_orthogonal']
    have hd : u < intrinsic C μ g s e hδ hE p H (R P):=by
      rw [heR];exact hRate U (by rwa [he] at hz)
    obtain ⟨O,ho,hoP,M,hM⟩:=lower_near C B μ g s hs₀ e σ hde hs hδ hD hE b hMaps p hp hp1 hμ H hW (R '' T) hB (R P) hu hd
    exact ⟨R ⁻¹' O,ho.preimage hR,hoP,M,fun Q hQ hQT=>hM (R Q) hQ ⟨Q,hQT,rfl⟩⟩)
  refine ⟨K,hK,hNZ,M,fun U hU n=>?_⟩
  simpa only [Jn,R,Submodule.starProjection_orthogonal'] using hM U.starProjection (star_mem U) hU n
end MultiplicativeConvolutions.ProjectionWitnessFamilies
