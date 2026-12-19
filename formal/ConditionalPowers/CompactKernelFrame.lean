import ConditionalPowers.FixedKernelFrame
import ConditionalPowers.TransverseParameterChart
import Mathlib.Tactic
noncomputable section
open Set Topology Filter Function
namespace ConditionalPowers.CompactKernelFrame
variable {X : Type*} [TopologicalSpace X]

/-- Bound a nonnegative quantitative constant on a single OPEN
neighborhood of a compact family, not just pointwise on that family. -/
theorem local_to_compact (K : Set X) (hK : IsCompact K) (G : X→ℝ→Prop)
    (hm : ∀ x a b,a≤b → G x a → G x b)
    (h : ∀ x∈K,∃ C : ℝ,0≤C ∧ ∀ᶠ y in 𝓝 x,G y C) :
    ∃ C : ℝ,0≤C ∧ ∃ U : Set X,IsOpen U ∧ K⊆U ∧ ∀ x∈U,G x C := by
  classical
  choose c hc hG using fun x:K=>h x.val x.property
  let O (x : K) := interior {z | G z (c x)}
  have hcov : K⊆⋃ x:K,O x := fun x hx=>mem_iUnion.mpr ⟨⟨x,hx⟩,mem_interior_iff_mem_nhds.mpr (hG ⟨x,hx⟩)⟩
  obtain ⟨F,hF⟩ := hK.elim_finite_subcover O (fun _=>isOpen_interior) hcov
  let C := ∑ x∈F,c x
  refine ⟨C,Finset.sum_nonneg (fun x _=>hc x),⋃ x∈F,O x,isOpen_biUnion (fun _ _=>isOpen_interior),hF,?_⟩
  intro x hx
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp hx
  have hxy' : x∈{z:X | G z (c y)} := interior_subset (s:={z:X | G z (c y)}) hxy
  exact hm x (c y) C (Finset.single_le_sum (fun i _=>hc i) hy) hxy'

variable {E V W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
open FixedKernelFrame TransverseParameterChart
local instance kernelComplete (P : E→L[ℝ]V) : CompleteSpace P.ker := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact P.isClosed_ker.isComplete.completeSpace_coe

set_option backward.isDefEq.respectTransparency false in
theorem compact_chart (K : Set (E→L[ℝ]V)) (hK : IsCompact K) (hOnto : ∀ P∈K,Surjective P) :
    ∃ C : ℝ,0≤C ∧ ∃ O : Set (E→L[ℝ]V),IsOpen O ∧ K⊆O ∧ ∀ P∈O,
      ∃ (T : E→L[ℝ] Coord E V) (Q : Coord E V→L[ℝ] E) (S : V→L[ℝ]E),
      ‖T‖≤1 ∧ ‖Q‖≤1 ∧ ‖S‖≤C ∧ (∀ x,‖T x‖=‖P.ker.orthogonalProjection x‖) ∧
      ∀ U : W→L[ℝ](E→L[ℝ]V), (∀ u,U u=((pre U Q) u).comp T+((pre U S) u).comp P) ∧
        (∀ u θ,((pre U Q) u).adjoint θ=T ((U u).adjoint θ)) ∧ ‖pre U S‖≤‖U‖*C := by
  apply local_to_compact K hK
  · intro P a b hab ha
    obtain ⟨T,Q,S,hT,hQ,hS,hk,h⟩ := ha
    refine ⟨T,Q,S,hT,hQ,hS.trans hab,hk,?_⟩
    intro U
    obtain ⟨h1,h2,h3⟩ := h U
    exact ⟨h1,h2,h3.trans (mul_le_mul_of_nonneg_left hab U.opNorm_nonneg)⟩
  · intro P hp
    obtain ⟨C,hC,H⟩ := nearby P (hOnto P hp)
    refine ⟨C,hC,?_⟩
    filter_upwards [H] with P' hx
    obtain ⟨T,Q,S,hT,hQ,hS,hAdj,hid,hN⟩ := hx
    refine ⟨T,Q,S,hT,hQ,hS,hN,?_⟩
    intro U
    obtain ⟨h1,h2⟩ := split U P' T Q S hid hAdj
    exact ⟨h1,h2,(bound U S).trans (mul_le_mul_of_nonneg_left hS U.opNorm_nonneg)⟩
#print axioms compact_chart
end ConditionalPowers.CompactKernelFrame
