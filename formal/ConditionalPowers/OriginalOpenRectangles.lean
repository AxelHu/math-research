import ConditionalPowers.CompactCodedWords
import Mathlib.Topology.Bases
import Mathlib.Tactic
noncomputable section
open Set Filter Function Topology MeasureTheory
namespace ConditionalPowers.OriginalOpenRectangles
open FirstGoodCylinders TransferStops
variable {I:Type*} [Fintype I] {A:I→Type*} [∀ i,TopologicalSpace (A i)] [∀ i,DiscreteTopology (A i)]
def atDepth (x:Addr A) (n:ℕ):Rect A:=fun i=>List.ofFn (fun j:Fin n=>x i j)
omit [Fintype I] [∀ i,TopologicalSpace (A i)] [∀ i,DiscreteTopology (A i)] in
theorem mem_depth (x y:Addr A) (n:ℕ):y∈rectangle (atDepth x n) ↔ ∀ i,∀ j:Fin n,y i j=x i j:=by
  constructor
  · intro h i j
    have hh:=h i ⟨j.val,by simp [atDepth]⟩
    simpa [atDepth,List.get_eq_getElem] using hh
  · intro h i j
    have hh:=h i ⟨j.val,by simpa [atDepth] using j.isLt⟩
    simpa [atDepth,List.get_eq_getElem] using hh
theorem opened (v:Rect A):IsOpen (rectangle v):=by
  have he:rectangle v=⋂ i,⋂ j:Fin (v i).length,(fun x:Addr A=>x i (j:ℕ)) ⁻¹' {(v i).get j}:=by ext x;simp [rectangle]
  rw [he];exact isOpen_iInter_of_finite fun i=>isOpen_iInter_of_finite fun j=>(isOpen_discrete _).preimage ((continuous_apply (j:ℕ)).comp (continuous_apply i))
omit [Fintype I] [∀ i,DiscreteTopology (A i)] in
/-- Every open set containing an address contains a whole synchronized
prefix about it, not just almost every point of such a prefix. -/
theorem shrink (x:Addr A) (U:Set (Addr A)) (o:IsOpen U) (hx:x∈U):
    ∃ n:ℕ,x∈rectangle (atDepth x n) ∧ rectangle (atDepth x n)⊆U:=by
  classical
  have xmem (n:ℕ):x∈rectangle (atDepth x n):=(mem_depth x x n).mpr fun _ _=>rfl
  by_contra! bad
  have counter (n:ℕ):∃ y∈rectangle (atDepth x n),y∉U:=by simpa only [not_subset] using bad n (xmem n)
  choose y inc out using counter
  have conv:Tendsto y atTop (𝓝 x):=tendsto_pi_nhds.mpr fun i=>tendsto_pi_nhds.mpr fun j=>by
    have agree:∀ᶠ n:ℕ in atTop,y n i j=x i j:=by
      filter_upwards [eventually_gt_atTop j] with n hn
      exact (mem_depth x (y n) n).mp (inc n) i ⟨j,hn⟩
    exact (tendsto_congr' agree).mpr tendsto_const_nhds
  have tail:∀ᶠ n in atTop,y n∈U:=conv (o.mem_nhds hx)
  obtain ⟨n,hn⟩:=tail.exists
  exact out n hn
/-- Extract countably many of the original parameter/source rectangles
from any family covering almost every pair. Picking uncountably many
separate null sets is never needed. -/
theorem countable_cover {P:Type*} [TopologicalSpace P] [SecondCountableTopology (P×Addr A)]
    [MeasurableSpace (P×Addr A)] (μ:Measure (P×Addr A)) {J:Type*} (U:J→Set P) (o:∀ j,IsOpen (U j))
    (v:J→Rect A) (cover:∀ᵐ z ∂μ,∃ j,z.1∈U j ∧ z.2∈rectangle (v j)):
    ∃ S:Set J,S.Countable ∧ ∀ᵐ z ∂μ,∃ j∈S,z.1∈U j ∧ z.2∈rectangle (v j):=by
  let R:=fun j=>U j ×ˢ rectangle (v j)
  obtain ⟨S,sc,eq⟩:=TopologicalSpace.isOpen_iUnion_countable R (fun j=>(o j).prod (opened (v j)))
  refine ⟨S,sc,cover.mono ?_⟩
  rintro z ⟨j,hj⟩
  have hz:z∈⋃ j,R j:=mem_iUnion.mpr ⟨j,hj⟩
  rw [←eq] at hz
  obtain ⟨i,hi,hx⟩:=mem_iUnion₂.mp hz
  exact ⟨i,hi,hx.1,hx.2⟩
#print axioms shrink
#print axioms countable_cover
end ConditionalPowers.OriginalOpenRectangles
