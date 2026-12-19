import ConditionalPowers.OriginalSectionMembers
import ConditionalPowers.OriginalGeometricGraph
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory Filter Topology
open scoped NNReal ENNReal
namespace ConditionalPowers.OriginalFamilyGraphSet
open OriginalSourceFamilies OriginalGeometricGraph OriginalMixedStarEdges OriginalPinnedGraph FibreMeasure
variable {F Y:Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] [HasBesicovitchCovering Y]
set_option maxHeartbeats 2500000 in
/-- The original countable §7 approximation is used just once for the whole graph. Even if every class return system, grouping and reparametrization differs, no additional mixed-star compatibility condition between approximants is needed. -/
theorem sets {a n k K:ℕ} {f:(Fin a→Y)→(Fin n→Y)→Fin k→ℝ} (order:OriginalOrderedEdges.Order a K f)
    (M:ℕ→Member F) {O:Set F} (ou:IsOpen O) (conn:IsPreconnected O) (ne:O.Nonempty)
    {G:F→Y} (mg:Measurable G) (an:AnalyticOnNhd ℝ G O) [∀ j,IsProbabilityMeasure ((M j).law O G)]
    (S:Set Y) (t:ℝ) (C:ℕ→Set Y) (cp:∀ j,IsCompact (C j)) (sub:∀ j,C j⊆S)
    (car:∀ j,∀ᵐ x ∂(M j).law O G,x∈C j) (d:ℕ→ℝ) (lim:Tendsto d atTop (𝓝 t))
    (large:∀ j,(K:ℝ)<d j) (nt:0≤t) (parts:ℕ→Set Y) (inc:S⊆⋃ j,parts j) (cover:∀ j,BoxProducts.coversAtMost (parts j) ⟨t,nt⟩)
    (data:∀ j,SectionData (M j) O G K (d j)):
    let P:={p∈OriginalGraphSetPass.tuples a S|Injective p ∧ OriginalGraphSetPass.SetLaw S t (f p)}
    dimH P=ENNReal.ofReal (a*t) ∧ P.Nonempty:=by
  classical
  let μ:=fun i=>(M i).law O G
  have ed (j):exactLocal (μ j) (d j):=by
    change exactLocal ((M j).law O G) _
    rw [(M j).law_eq ou mg]
    exact ConditionalMixtures.exactLocal_smul _ (data j).observed (by change ((M j).weight:ℝ≥0∞)≠0;exact mt ENNReal.coe_eq_zero.mp (M j).positive.ne') ENNReal.coe_ne_top
  apply OriginalGeometricGraph.sets order S t μ C cp sub car d lim ed large nt parts inc cover
  intro i l b s hs hk j E
  obtain ⟨v,rfl⟩:=Nat.exists_eq_succ_of_ne_zero hs
  let Q:Fin (v+1)→Member F:=fun z=>Sum.elim (fun _:Fin a=>M i) (fun _:Fin b=>M l) (j z)
  have h:=Member.star Q (M l) ou conn ne mg an E (data l) hk (large l)
  have eq:(fun z=>mixed (fun _:Fin a=>μ i) (μ l) (j z))=fun z=>(Q z).law O G:=by
    funext z;cases hq:j z <;>simp [Q,mixed,hq,μ]
  rw [eq];exact h
/-- Only the limiting dimension must clear k. The low-dimensional beginning of the §7 sequence is not used. -/
theorem fromLimit {a n k K:ℕ} {f:(Fin a→Y)→(Fin n→Y)→Fin k→ℝ} (order:OriginalOrderedEdges.Order a K f)
    (M:ℕ→Member F) {O:Set F} (ou:IsOpen O) (conn:IsPreconnected O) (ne:O.Nonempty)
    {G:F→Y} (mg:Measurable G) (an:AnalyticOnNhd ℝ G O) [∀ j,IsProbabilityMeasure ((M j).law O G)]
    (S:Set Y) (t:ℝ) (C:ℕ→Set Y) (cp:∀ j,IsCompact (C j)) (sub:∀ j,C j⊆S)
    (car:∀ j,∀ᵐ x ∂(M j).law O G,x∈C j) (d:ℕ→ℝ) (lim:Tendsto d atTop (𝓝 t))
    (big:(K:ℝ)<t) (nt:0≤t) (parts:ℕ→Set Y) (inc:S⊆⋃ j,parts j) (cover:∀ j,BoxProducts.coversAtMost (parts j) ⟨t,nt⟩)
    (data:∀ j,SectionData (M j) O G K (d j)):
    let P:={p∈OriginalGraphSetPass.tuples a S|Injective p ∧ OriginalGraphSetPass.SetLaw S t (f p)}
    dimH P=ENNReal.ofReal (a*t) ∧ P.Nonempty:=by
  obtain ⟨N,tail⟩:=eventually_atTop.mp (lim.eventually (lt_mem_nhds big))
  exact sets order (fun j=>M (j+N)) ou conn ne mg an S t (fun j=>C (j+N)) (fun j=>cp _) (fun j=>sub _)
    (fun j=>car _) (fun j=>d (j+N)) (lim.comp (tendsto_add_atTop_nat N)) (fun j=>tail (j+N) (Nat.le_add_left _ _)) nt parts inc cover (fun j=>data _)
#print axioms sets
#print axioms fromLimit
end ConditionalPowers.OriginalFamilyGraphSet
