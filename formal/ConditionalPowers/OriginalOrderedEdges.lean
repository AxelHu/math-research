import ConditionalPowers.OriginalMixedStarEdges
import ConditionalPowers.OriginalPinnedGraph
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Tactic
noncomputable section
open Set Filter Function MeasureTheory ProbabilityTheory Topology Metric
open scoped RealInnerProductSpace NNReal
namespace ConditionalPowers.OriginalOrderedEdges
open OriginalMixedStarEdges OriginalPinnedGraph OriginalGraphFiniteStep FibreMeasure
variable {Y:Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
private theorem pi_lip {Z:Type*} [PseudoMetricSpace Z] {s:ℕ} (f:Fin s→Z→ℝ) (h:∀ i,LocallyLipschitz (f i)):
    LocallyLipschitz (fun z i=>f i z):=by
  classical
  intro x;choose C U nhd each using fun i=>h i x
  refine ⟨∑ i,C i,⋂ i,U i,iInter_mem.mpr nhd,LipschitzOnWith.of_dist_le_mul fun x hx y hy=>?_⟩
  apply (dist_pi_le_iff (by positivity)).mpr;intro i
  exact ((each i).dist_le_mul _ (mem_iInter.mp hx i) _ (mem_iInter.mp hy i)).trans (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (Finset.single_le_sum (fun j _=>zero_le (C j)) (Finset.mem_univ i))) dist_nonneg)
omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem new_lip {a n s:ℕ} (pins:Fin a→Y) (j:Fin s↪Fin a⊕Fin n) (E:Fin s→Edge Y):
    LocallyLipschitz (newEdges j (actual E) pins):=by
  classical
  apply pi_lip
  intro i
  let old:=fun z:(Fin n→Y)×Y=>Sum.elim pins z.1 (j i)
  have ho:LocallyLipschitz old:=by
    rcases h:j i with v|v
    · simpa [old,h] using (LocallyLipschitz.const (α:=(Fin n→Y)×Y) (pins v))
    · simpa [old,h] using (LipschitzWith.eval (α:=fun _:Fin n=>Y) v).locallyLipschitz.comp (LipschitzWith.prod_fst).locallyLipschitz
  change LocallyLipschitz (fun z:(Fin n→Y)×Y=>val (E i) (old z) z.2)
  have snd:LocallyLipschitz (Prod.snd:(Fin n→Y)×Y→Y):=LipschitzWith.prod_snd.locallyLipschitz
  cases E i with
  | dot=>exact (contDiff_inner (𝕜:=ℝ) (E:=Y) (n:=1)).locallyLipschitz.comp (ho.prodMk snd)
  | length N C l nn hom zero J an der=>
    have diff:LocallyLipschitz (fun z:Y×Y=>z.2-z.1):=(contDiff_snd.sub contDiff_fst : ContDiff ℝ 1 (fun z:Y×Y=>z.2-z.1)).locallyLipschitz
    exact l.locallyLipschitz.comp (diff.comp (ho.prodMk snd))
/-- A real ordered graph requires just an embedding of the earlier neighbors and a choice of norm or dot product per incident edge. No regularity, graph density, or posterior appears in the combinatorial object. -/
inductive Order (a K:ℕ):{n k:ℕ}→((Fin a→Y)→(Fin n→Y)→Fin k→ℝ)→Prop
  | empty: Order a K (fun _ _=>(0:Fin 0→ℝ) : (Fin a→Y)→(Fin 0→Y)→Fin 0→ℝ)
  | snoc {n k s:ℕ} {f:(Fin a→Y)→(Fin n→Y)→Fin k→ℝ} (prev:Order a K f) (j:Fin s↪Fin a⊕Fin n) (edge:Fin s→Edge Y) (bound:s≤K):
      Order a K (fun p=>add (f p) (newEdges j (actual edge) p))
theorem build {a n k K:ℕ} {f:(Fin a→Y)→(Fin n→Y)→Fin k→ℝ} (order:Order a K f)
    (m:Fin a→Measure Y) [∀ i,IsProbabilityMeasure (m i)] (μ:Measure Y) [IsProbabilityMeasure μ] (t:ℝ)
    (stars:∀ {b s:ℕ},s≠0 → s≤K → ∀ (j:Fin s↪Fin a⊕Fin b) (E:Fin s→Edge Y),∀ᵐ p ∂Measure.pi (fun i=>mixed m μ (j i)),μ.map (actual E p)≪volume ∧ ∀ᵐ v ∂μ.map (actual E p),exactLocal (condDistrib id (actual E p) μ v) (t-s)):
    (∀ p,LocallyLipschitz (f p)) ∧ Build m μ t K f:=by
  induction order with
  | empty=>exact ⟨fun _=>LocallyLipschitz.const _,.empty⟩
  | @snoc n k s f hist j E bound ih=>
    have pair (p:Fin a→Y):LocallyLipschitz (fun z:(Fin n→Y)×Y=>(f p z.1,newEdges j (actual E) p z)):=
      ((ih.1 p).comp LipschitzWith.prod_fst.locallyLipschitz).prodMk (new_lip p j E)
    let b:=OriginalGraphSourceChart.chart (E:=Y) n
    have inv:Isometry b.symm:=isometry_iff_dist_eq.mpr (fun x y=>by simpa [b] using ((OriginalGraphSourceChart.isometry (E:=Y) n).dist_eq (b.symm x) (b.symm y)).symm)
    refine ⟨fun p=>(OriginalGraphOutputChart.lip k s).locallyLipschitz.comp ((pair p).comp inv.lipschitz.locallyLipschitz),?_⟩
    apply Build.snoc ih.2 j (actual E) (fun p=>(new_lip p j E).continuous.measurable) bound _ (fun hn=>stars hn bound j E)
    intro p R;apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact _ (pair p).locallyLipschitzOn
    simpa only [Metric.closedBall,dist_zero_right] using (isCompact_closedBall (0:(Fin n→Y)×Y) (R:ℝ))
#print axioms new_lip
#print axioms build
end ConditionalPowers.OriginalOrderedEdges
