import ConditionalPowers.OriginalGraphSameSource
import ConditionalPowers.OriginalGraphUnscale
import ConditionalPowers.OriginalGraphArity
import ConditionalPowers.OriginalPositiveDomain
import Mathlib.Tactic
noncomputable section
open ProbabilityTheory MeasureTheory Set Filter Function Real Metric Topology
open scoped ENNReal NNReal FourierTransform
namespace ConditionalPowers.OriginalGeometricGraph
open OrdinaryStop TransferStops BernoulliPrepend StoppedAffineProduct StoppedDoubleDeletion NormalizedWordOperator
open OriginalStarMotion OriginalStarRows BandDeletion LocalizedTail RealStopGeometry
open PhysicalSimilarityCriterion FirstGoodCylinders PhysicalJointRows PhysicalBandDensity FibreMeasure QuantifiedCylinders
open OriginalMixedStarMaps OriginalMixedStarArms OriginalMixedStarJet OriginalMixedStarRows OriginalChartStrictness
open OriginalMixedStarEdges OriginalGraphFiniteStep OriginalPinnedGraph
variable {Y:Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] [HasBesicovitchCovering Y]
set_option maxHeartbeats 2200000 in
/-- One fixed original system for all vertices. No star source, family of normalizers, pin/centre density, grouping, analytic-nullity or conditional probability is an input. The same finite arity-indexed Section 2 linear tests work for every graph and every permitted ordering. The conclusion is for the original finite restricted law itself. -/
theorem singleSource
    {F:Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {J:Type} [Fintype J] [DecidableEq J] {Ac Tc:J→Type}
    [∀ j,Fintype (Ac j)] [∀ j,MeasurableSpace (Ac j)] [∀ j,MeasurableSingletonClass (Ac j)]
    [∀ j,NormedAddCommGroup (Tc j)] [∀ j,NormedSpace ℝ (Tc j)] [∀ j,FiniteDimensional ℝ (Tc j)]
    [∀ j,MeasurableSpace (Tc j)] [∀ j,BorelSpace (Tc j)] [∀ j,SecondCountableTopology (Tc j)]


    [StandardBorelSpace (∀ j,Tc j)] [HasBesicovitchCovering (∀ j,Tc j)]
    [∀ j,TopologicalSpace (Ac j)] [∀ j,DiscreteTopology (Ac j)] [∀ j,BorelSpace (Ac j)] [∀ j,Nonempty (Ac j)]
    (p':∀ j,Measure (Ac j)) [∀ j,IsProbabilityMeasure (p' j)]
    (Lc:∀ j,Ac j→Tc j→L[ℝ]Tc j) (bc:∀ j,Ac j→Tc j) (ec:∀ j,(ℕ→Ac j)→Tc j)
    (mec:∀ j,Measurable (ec j)) (cec:Continuous (RealStopGeometry.eval ec))
    (er:∀ j x,ec j x=bc j (x 0)+Lc j (x 0) (ec j (fun l=>x (l+1))))
    (dc:∀ j,Ac j→ℝ) (pc:∀ j,Ac j) (lc:∀ j a x,‖Lc j a x‖=exp (-dc j a)*‖x‖)
    {Dc m' Rc:ℝ} (hDc:0≤Dc) (maxc:∀ j a,dc j a≤Dc) (hm':0<m') (hd':∀ j a,m'≤dc j a) (hRc:0≤Rc) (cr:∀ x,‖RealStopGeometry.eval ec x‖≤Rc)
    (positive:∀ j a,0<p' j {a})
    (spans:∀ j,affineSpan ℝ (Set.range (ec j))=⊤)
    (e:(∀ j,Tc j)≃L[ℝ]F)
    (O:Set F) (oO:IsOpen O) (con:IsPreconnected O) (hit:∃ z,e (RealStopGeometry.eval ec z)∈O)
    (G:F→Y) (mg:Measurable G) (an:AnalyticOnNhd ℝ G O)
    {a n k K:ℕ} {f:(Fin a→Y)→(Fin n→Y)→Fin k→ℝ} (order:OriginalOrderedEdges.Order a K f)
    {ι:Type} [Countable ι] (U:ι→Submodule ℝ F) (whole:ι) (ut:U whole=⊤) (h:ι→ℝ) (hw:h whole=0) (hp:∀ i,i≠whole → 0<h i)
    (t r:ℝ) (big:(K:ℝ)<t) (src:∀ i,∃ x∈O,t≤rk (fderiv ℝ G x) (U i)+h i)
    (data:∀ v:ℕ,v+1≤K→Nonempty (OriginalGraphArity.Data (v+1) ((addressLaw p').map (RealStopGeometry.eval ec)) e (frames Lc dc pc) U h))
    (sd:exactLocal ((addressLaw p').map (RealStopGeometry.eval ec)) r) (ed:exactLocal (((((addressLaw p').map (RealStopGeometry.eval ec))).restrict (e ⁻¹' O)).map (G ∘ e)) t):
    let ξ:=(addressLaw p').map (RealStopGeometry.eval ec)
    let ρ:=(ξ.restrict (e ⁻¹' O)).map (G ∘ e)
    ∀ᵐ p ∂config ρ a,(config ρ n).map (f p)≪volume ∧
      ∀ᵐ y ∂(config ρ n).map (f p),exactLocal (condDistrib id (f p) (config ρ n) y) (n*t-k):=by
  classical
  intro ξ ρ
  letI:IsProbabilityMeasure ξ:=Measure.isProbabilityMeasure_map cec.measurable.aemeasurable
  have rkK:K<Module.finrank ℝ F:=by
    obtain ⟨z,_,rankz⟩:=src whole
    rw [hw,add_zero] at rankz
    have lim:rk (fderiv ℝ G z) (U whole)≤Module.finrank ℝ F:=
      (LinearMap.finrank_range_le _).trans (Submodule.finrank_le _)
    have bd:(K:ℝ)<(Module.finrank ℝ F:ℝ):=big.trans_le (rankz.trans (by exact_mod_cast lim))
    exact_mod_cast bd
  have pre:=oO.preimage e.continuous
  obtain ⟨c,cp,hpμ⟩:=OriginalPositiveDomain.normalization p' positive (RealStopGeometry.eval ec) cec.measurable cec pre hit (G ∘ e) (mg.comp e.continuous.measurable)
  let μ:=c • ρ
  letI:IsProbabilityMeasure μ:=hpμ
  have edμ:exactLocal μ t:=ConditionalMixtures.exactLocal_smul ρ ed (show (c:ℝ≥0∞)≠0 by exact_mod_cast cp.ne') ENNReal.coe_ne_top
  have once {s:ℕ} (hs:s≠0) (sk:s≤K) (E:Fin s→Edge Y):Source E (fun _=>μ) μ t:=by
    obtain ⟨v,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hs
    letI:MeasurableSpace (F→L[ℝ]V (v+1)):=borel _
    letI:BorelSpace (F→L[ℝ]V (v+1)):=⟨rfl⟩
    obtain ⟨D⟩:=data v sk
    have lt:((v+1:ℕ):ℝ)<t:=(by exact_mod_cast sk : ((v+1:ℕ):ℝ)≤(K:ℝ)).trans_lt big
    exact Source.same p' Lc bc ec mec cec er dc pc lc hDc maxc hm' hd' hRc cr positive spans e O oO con
      (let ⟨z,hz⟩:=hit;⟨_,hz⟩) G mg an E (sk.trans_lt rkK) D.dim D.joint D.hsc D.hscJ D.invariant D.invariantJ U whole ut h hw hp t r lt src D.low D.attained D.attainedJ c D.grid D.gridJ sd ed
  have phys {b s:ℕ} (hs:s≠0) (sk:s≤K) (j:Fin s↪Fin a⊕Fin b) (E:Fin s→Edge Y):
      Source E (fun i=>mixed (fun _:Fin a=>μ) μ (j i)) μ t:=by
    have eq:(fun i=>mixed (fun _:Fin a=>μ) μ (j i))=fun _=>μ:=by funext i;cases j i <;>rfl
    rw [eq];exact once hs sk E
  have built:=OriginalOrderedEdges.build order (fun _:Fin a=>μ) μ t (fun hs sk j E=>star (phys hs sk j E))
  apply OriginalGraphUnscale.law ρ c cp f (fun p=>(built.1 p).continuous.measurable) t
  exact OriginalPinnedGraph.law (fun _:Fin a=>μ) μ edμ big built.2
#print axioms singleSource
end ConditionalPowers.OriginalGeometricGraph
