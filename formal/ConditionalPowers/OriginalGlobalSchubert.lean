import ConditionalPowers.OriginalPlaneAtlas
import ConditionalPowers.OriginalSchubertExceptions
import ConditionalPowers.OriginalExceptionalHull
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory
open scoped ENNReal
namespace ConditionalPowers.OriginalGlobalSchubert
open OriginalPlaneAtlas
variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [FiniteDimensional ℝ Z]
def variety (k:ℕ) (V:Submodule ℝ Z) (u:ℕ):Set (Z→L[ℝ]Z):=
  {P | (∃ W:Submodule ℝ Z,Module.finrank ℝ W=k ∧ P=W.starProjection) ∧ Module.finrank ℝ (P.comp V.subtypeL).range≤u}
theorem chart_rank {Y:Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (P:Z→L[ℝ]Y) (V:Submodule ℝ Z):
    Module.finrank ℝ (P.kerᗮ.starProjection.comp V.subtypeL).range=Module.finrank ℝ (P.comp V.subtypeL).range:=by
  let P':=P.kerᗮ.starProjection
  have ker:P'.ker=P.ker:=by dsimp only [P'];rw [Submodule.ker_starProjection,Submodule.orthogonal_orthogonal]
  have eq:(P'.comp V.subtypeL).ker=(P.comp V.subtypeL).ker:=by
    ext v;change (v:Z)∈P'.ker ↔ (v:Z)∈P.ker;rw [ker]
  have a:=(P'.comp V.subtypeL).toLinearMap.finrank_range_add_finrank_ker
  have b:=(P.comp V.subtypeL).toLinearMap.finrank_range_add_finrank_ker
  rw [eq] at a;change Module.finrank ℝ (P'.comp V.subtypeL).range=_;omega
/-- Transport chartwise exceptions to the *actual* Grassmann space in its
operator-gap metric. No measurable-image assumption is used. -/
theorem join {m k:ℕ} (B:Module.Basis (Fin m) ℝ Z) (S:Index m k→Set (E (k*(m-k)))) (n:ℕ)
    (h:∀ j,dimH (S j)≤(n:ℝ≥0∞)):
    dimH (⋃ j:Index m k,(fun a=>(Q B j a).kerᗮ.starProjection) '' (S j))≤(n:ℝ≥0∞):=by
  classical
  rw [dimH_iUnion];apply iSup_le;intro j
  obtain ⟨K,lip⟩:=OriginalPlaneAtlas.lip B j
  exact (OriginalPlaneChartMetric.image (Q B j) (R B j) (inverse B j) K lip (S j)).trans (h j)
/-- Global dimension of the entire incidence variety for the actual
orthogonal projections, not the part of a stratum in one chart. -/
theorem bound {m k:ℕ} (B:Module.Basis (Fin m) ℝ Z) (V:Submodule ℝ Z) (u:ℕ) (uk:u≤k) (uv:u≤Module.finrank ℝ V):
    dimH (variety k V u)≤((k*(m-k)-(k-u)*(Module.finrank ℝ V-u):ℕ):ℝ≥0∞):=by
  classical
  let S:=fun j:Index m k=>{a:E (k*(m-k))|Module.finrank ℝ ((Q B j a).comp V.subtypeL).range≤u}
  have sub:variety k V u⊆⋃ j:Index m k,(fun a=>(Q B j a).kerᗮ.starProjection) '' (S j):=by
    rintro P ⟨⟨W,hw,rfl⟩,hp⟩
    obtain ⟨j,a,eq⟩:=cover B W hw
    have hp':(Q B j a).kerᗮ.starProjection=W.starProjection:=congrArg (fun K:Submodule ℝ Z=>K.starProjection) eq
    refine mem_iUnion.mpr ⟨j,a,?_,hp'⟩
    change Module.finrank ℝ ((Q B j a).comp V.subtypeL).range≤_
    rw [←chart_rank,hp'];exact hp
  apply (dimH_mono sub).trans;apply join;intro j
  let H':=(H B j).comp V.subtypeL
  let T':=(T B j).comp V.subtypeL
  have result:=OriginalSchubertChart.bound H' T' (fun x hx ht=>Subtype.ext (coords B j x.val hx ht))
    (matrixEq k (m-k)).toContinuousLinearMap (matrixEq k (m-k)).surjective u (by simpa using uk) uv
  simpa [S,E,TubeGridLabels.E] using result
#print axioms chart_rank
#print axioms join
#print axioms bound
end ConditionalPowers.OriginalGlobalSchubert
