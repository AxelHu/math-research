import ConditionalPowers.OriginalMixedStarGlobal
import ConditionalPowers.OriginalRestrictedStarLaw
import ConditionalPowers.OriginalLengthStarPatch
import ConditionalPowers.OriginalLengthStarMaps
import ConditionalPowers.OriginalStarAddressTransfer
import ConditionalPowers.OriginalMixedStarMaps
import ConditionalPowers.OriginalPinImageTransfer
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic
noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Function Real Metric Topology
open scoped ENNReal FourierTransform
namespace ConditionalPowers.OriginalLengthStarLaw
open OrdinaryStop TransferStops BernoulliPrepend StoppedAffineProduct StoppedDoubleDeletion NormalizedWordOperator
variable {I:Type*} [Fintype I] [DecidableEq I] {A T:I→Type*}
    [∀ i,Fintype (A i)] [∀ i,MeasurableSpace (A i)] [∀ i,MeasurableSingletonClass (A i)]
    [∀ i,NormedAddCommGroup (T i)] [∀ i,NormedSpace ℝ (T i)] [∀ i,FiniteDimensional ℝ (T i)]
    [∀ i,MeasurableSpace (T i)] [∀ i,BorelSpace (T i)] [∀ i,SecondCountableTopology (T i)]
open OriginalStarMotion OriginalStarRows BandDeletion LocalizedTail RealStopGeometry
variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
open PhysicalSimilarityCriterion FirstGoodCylinders PhysicalJointRows PhysicalBandDensity FibreMeasure QuantifiedCylinders
variable {J:Type*} [Fintype J] [DecidableEq J] {Ac Tc:J→Type*}
    [∀ j,Fintype (Ac j)] [∀ j,MeasurableSpace (Ac j)] [∀ j,MeasurableSingletonClass (Ac j)]
    [∀ j,NormedAddCommGroup (Tc j)] [∀ j,NormedSpace ℝ (Tc j)] [∀ j,FiniteDimensional ℝ (Tc j)]
    [∀ j,MeasurableSpace (Tc j)] [∀ j,BorelSpace (Tc j)] [∀ j,SecondCountableTopology (Tc j)]

open OriginalMixedStarMaps OriginalMixedStarArms OriginalMixedStarJet OriginalMixedStarRows OriginalChartStrictness
set_option maxHeartbeats 2200000 in
/-- True lengths and dot products have regular densities on whole genuine source cylinders, not just absolute continuity. Rerun the same local Fourier gain on the actual Jacobian, using the proved passage of isolated motion through its varying scalar multipliers. This avoids claiming that arbitrary measurable output relabelings preserve a translation modulus. -/
theorem law {Y:Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] [HasBesicovitchCovering Y]
    [StandardBorelSpace (∀ i,T i)] [StandardBorelSpace (∀ j,Tc j)] [HasBesicovitchCovering (∀ j,Tc j)]
    {n:ℕ} [MeasurableSpace (F→L[ℝ]V (n+1))] [BorelSpace (F→L[ℝ]V (n+1))] [∀ j,TopologicalSpace (Ac j)] [∀ j,DiscreteTopology (Ac j)] [∀ j,BorelSpace (Ac j)] [∀ j,Nonempty (Ac j)]
    (p:∀ i,Measure (A i)) [∀ i,IsProbabilityMeasure (p i)] (pos:∀ i a,0<p i {a})
    (L:∀ i,A i→T i→L[ℝ]T i) (b:∀ i,A i→T i) (code:∀ i,(ℕ→A i)→T i) (mc:∀ i,Measurable (code i))
    (rec:∀ i x,code i x=b i (x 0)+L i (x 0) (code i (fun j=>x (j+1))))
    (d:∀ i,A i→ℝ) {m D:ℝ} (hm:0<m) (hd:∀ i a,m≤d i a) (hD:0≤D) (hmax:∀ i a,d i a≤D) (pad:∀ i,A i)
    (hL:∀ i a x,‖L i a x‖=exp (-d i a)*‖x‖) {R:ℝ} (hR:0≤R) (rad:∀ x,‖RealStopGeometry.eval code x‖≤R)
    (full:∀ u:(∀ i,T i)→L[ℝ]ℝ,‖u‖=1 → ∃ x y,u (RealStopGeometry.eval code x)≠u (RealStopGeometry.eval code y))
    (p':∀ j,Measure (Ac j)) [∀ j,IsProbabilityMeasure (p' j)]
    (Lc:∀ j,Ac j→Tc j→L[ℝ]Tc j) (bc:∀ j,Ac j→Tc j) (ec:∀ j,(ℕ→Ac j)→Tc j)
    (mec:∀ j,Measurable (ec j)) (cec:Continuous (RealStopGeometry.eval ec))
    (er:∀ j x,ec j x=bc j (x 0)+Lc j (x 0) (ec j (fun l=>x (l+1))))
    (dc:∀ j,Ac j→ℝ) (pc:∀ j,Ac j) (lc:∀ j a x,‖Lc j a x‖=exp (-dc j a)*‖x‖)
    {Dc m' Rc:ℝ} (hDc:0≤Dc) (maxc:∀ j a,dc j a≤Dc) (hm':0<m') (hd':∀ j a,m'≤dc j a) (hRc:0≤Rc) (cr:∀ x,‖RealStopGeometry.eval ec x‖≤Rc)
    (e:(∀ j,Tc j)≃L[ℝ]F) (group:(∀ i,T i)≃L[ℝ](Fin (n+1)→F))
    (O:Set F) (oO:IsOpen O) (con:IsPreconnected O) (ne:O.Nonempty)
    (G:F→Y) (mg:Measurable G) (an:AnalyticOnNhd ℝ G O)
    (S:Fin (n+1)→F≃ₜF) (sa:∀ i z,AnalyticAt ℝ (S i) z) (edge:Fin (n+1)→OriginalMixedStarEdges.Edge Y)
    (rank:n+1<Module.finrank ℝ F)
    (dim:((∀ j,Tc j)→L[ℝ](Fin (n+1)→ℝ))→ℝ) (joint:((∀ j,Tc j)→L[ℝ](Option (Fin (n+1))→ℝ))→ℝ)
    (hsc:LowerSemicontinuous fun M:F→L[ℝ]V (n+1)=>dim ((EuclideanTailCap.supMap (n+1)).comp (M.comp e.toContinuousLinearMap)))
    (hscJ:LowerSemicontinuous fun q:(F→L[ℝ]V (n+1))×Metric.sphere (0:F) 1=>joint ((join ((EuclideanTailCap.supMap (n+1)).comp q.1) (innerSL ℝ q.2.val)).comp e.toContinuousLinearMap))
    (hi:∀ M B,B∈closure (frames Lc dc pc) → dim (M.comp B)=dim M)
    (hj:∀ M B,B∈closure (frames Lc dc pc) → joint (M.comp B)=joint M)
    {ι:Type*} [Countable ι] (U:ι→Submodule ℝ F) (whole:ι) (ut:U whole=⊤) (h:ι→ℝ) (hw:h whole=0) (hp:∀ i,i≠whole → 0<h i)
    (t r:ℝ) (big:((n+1:ℕ):ℝ)<t) (src:∀ i,∃ x∈O,t≤rk (fderiv ℝ G x) (U i)+h i)
    (lo:∀ M i,dim (M.comp e.toContinuousLinearMap)≤rk M (U i)+h i)
    (att:∀ M,∃ i,dim (M.comp e.toContinuousLinearMap)=rk M (U i)+h i)
    (loJ:∀ M i,joint (M.comp e.toContinuousLinearMap)≤rk M (U i)+h i)
    (attJ:∀ M,∃ i,joint (M.comp e.toContinuousLinearMap)=rk M (U i)+h i)
    (mPin:Fin (n+1)→Measure F) [∀ i,IsFiniteMeasure (mPin i)]
    (nullPin:∀ i x δ,0<δ → OriginalPinProductNull.familyNull (mPin i) (ball x δ))
    (ν₀:Measure (∀ i,T i)) [IsFiniteMeasure ν₀]:
    let E:=RealStopGeometry.eval ec
    let ν:=(addressLaw p).map (RealStopGeometry.eval code)
    let μ:=addressLaw p'
    let ξ:=μ.map E
    let O₀:=e ⁻¹' O
    let γ:=pins G (fun i=>S i) ∘ group
    let ρ:=(ξ.restrict O₀).map (G ∘ e)
    ν₀≪ν → ν.map group=Measure.pi mPin → (∀ᵐ a ∂ν₀.map group,∀ i,S i (a i)∈O) →
    OriginalPinProductNull.familyNull (ξ.map e) O → DimensionSourceCap.UniformGridInput ξ dim → DimensionSourceCap.UniformGridInput ξ joint →
    exactLocal ξ r → exactLocal ρ t →
    ∀ᵐ u ∂ν₀.map γ,
      (ρ.map (OriginalLengthStarJet.output edge u)≪volume) ∧
      (∃ A₀:Set (Rect Ac), ρ.map (OriginalLengthStarJet.output edge u)=Measure.sum (fun w:{w:Sync Ac // First A₀ w}=>((μ.restrict (fibre w.val)).map (fun z=>OriginalLengthStarJet.output edge u (G (e (E z)))))) ∧
        ∀ w:{w:Sync Ac // First A₀ w},Regular ((μ.restrict (fibre w.val)).map (fun z=>OriginalLengthStarJet.output edge u (G (e (E z)))))) ∧
      ∀ᵐ y ∂ρ.map (OriginalLengthStarJet.output edge u),exactLocal (condDistrib id (OriginalLengthStarJet.output edge u) ρ y) (t-(n+1:ℕ)) ∧
        exactLocal (condDistrib id (fun x=>OriginalLengthStarJet.output edge u (G (e x))) (ξ.restrict O₀) y) (r-(n+1:ℕ)):=by
  classical
  intro E ν μ ξ O₀ γ ρ ac grouped pinsIn nullC grid gridJ sd ed
  let T':=fun i:Fin (n+1)=>(S i:F→F)
  let f:=fun q:(∀ i,T i)×Y=>OriginalLengthStarJet.output edge (γ q.1) q.2
  let P:=OriginalLengthStarJet.mat edge G T'
  let D':=OriginalLengthStarJet.dp edge G T'
  have mγ:Measurable γ:=(mpins G mg T' (fun i=>(S i).continuous.measurable)).comp group.continuous.measurable
  have mF:Measurable f:=(OriginalLengthStarMaps.out edge).comp ((mγ.comp measurable_fst).prodMk measurable_snd)
  have ac':ν₀.map group≪Measure.pi mPin:=by
    rw [←grouped]
    apply Measure.AbsolutelyContinuous.mk;intro N mN z
    rw [Measure.map_apply group.continuous.measurable mN] at z ⊢
    exact ac z
  have eq:((ξ.map e).restrict O).map G=ρ:=by rw [Measure.restrict_map e.continuous.measurable oO.measurableSet,Measure.map_map mg e.continuous.measurable]
  have global':=OriginalMixedStarGlobal.global_data mPin (ν₀.map group) ac' (ξ.map e) O oO con ne nullC nullPin G mg an S sa (OriginalMixedStarEdges.arm ∘ edge) pinsIn U whole ut h hw hp t big (eq ▸ ed) src
    (fun M=>dim (M.comp e.toContinuousLinearMap)) (fun M=>joint (M.comp e.toContinuousLinearMap)) lo att attJ
  have sep:=OriginalStarCoincidences.full (ν₀.map group) (ξ.map e) O oO G mg T' (fun i=>(S i).continuous.measurable) t ((Nat.cast_nonneg (n+1)).trans_lt big) (eq ▸ ed) pinsIn
  have raw:∀ᵐ q ∂(ν₀.map group).prod ((ξ.map e).restrict O),OriginalStarSourceCoordinates.At (ContinuousLinearEquiv.refl ℝ F) (fun a x=>OriginalLengthStarJet.output edge (pins G T' a) (G x)) P D' (fun M=>dim (M.comp e.toContinuousLinearMap)) (fun M=>joint (M.comp e.toContinuousLinearMap)) q:=by
    filter_upwards [global',sep] with q hsq hs
    apply OriginalLengthStarPatch.lift edge O oO G an T' sa U h _ _ lo att loJ attJ q hs
    simpa [OriginalStarSourceCoordinates.At,T'] using hsq
  have addr:=OriginalStarAddressTransfer.address group e ν₀ μ E cec.measurable O oO.measurableSet (fun a x=>OriginalLengthStarJet.output edge (pins G T' a) (G x)) P D' dim joint raw
  have lG:LocallyLipschitzOn O₀ (G ∘ e):=by
    intro x hx
    have a:AnalyticAt ℝ (G ∘ e) x:=(an _ hx).comp (e.toContinuousLinearMap.analyticAt x)
    obtain ⟨K,T,hT,hl⟩:=(a.contDiffAt (n:=1)).exists_lipschitzOnWith
    exact ⟨K,T,mem_nhdsWithin_of_mem_nhds hT,hl⟩
  have msec (y:∀ j,Tc j):Measurable (fun a:(∀ i,T i)=>P (group a,e y)):=(OriginalLengthStarMaps.section' edge G mg T' (fun i=>(S i).continuous.measurable) (e y)).comp group.continuous.measurable
  have old:=OriginalRestrictedStarLaw.law p pos L b code mc rec d hm hd hD hmax pad hL hR rad full p' Lc bc ec mec cec er dc pc lc hDc maxc hm' hd' hRc cr
    e (G ∘ e) (mg.comp e.continuous.measurable) O₀ (oO.preimage e.continuous) lG f mF univ isOpen_univ (fun a=>OriginalLengthStarMaps.lip edge (γ a))
    (fun z=>P (group z.1,e z.2)) (fun z=>(D' (group z.1,e z.2)).comp group.toContinuousLinearMap) msec (Nat.zero_lt_succ n) rank dim joint hsc hscJ hi hj t r ν₀
    ac grid gridJ (ae_of_all _ fun _=>mem_univ _) sd ed addr
  apply OriginalPinImageTransfer.image ν₀ γ mγ
  filter_upwards [old] with a ha
  refine ⟨?_,ha⟩
  obtain ⟨Z,pieces,reg⟩:=ha.1
  rw [pieces];apply Measure.absolutelyContinuous_sum_left;intro i
  obtain ⟨g,hg,_⟩:=reg i
  rw [hg];exact withDensity_absolutelyContinuous _ _
#print axioms law
end ConditionalPowers.OriginalLengthStarLaw
