import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Cover the compact set of identically deficient parameters by finitely many neighbourhoods carrying uniform entropy certificates. On the remaining compact set every analytic test is genuinely nonzero somewhere. -/
noncomputable section
namespace MultiplicativeConvolutions.CompactWitnessDichotomy
open Set
variable {X Y : Type*} [TopologicalSpace X]
theorem separate (T : Set X) (hT : IsCompact T) (f : X→Y→ℝ) (hf : ∀ y,Continuous (fun x=>f x y))
    (Ω : Set Y) (J : ℕ→X→ℝ) (u : ℝ)
    (h : ∀ x∈T,(∀ y∈Ω,f x y=0)→∃ O : Set X,IsOpen O ∧ x∈O ∧ ∃ M : ℝ,
      ∀ z∈O,z∈T→∀ n : ℕ,u*n-M≤J n z) :
    ∃ K : Set X,IsCompact K ∧ K⊆T ∧ (∀ z∈K,∃ y∈Ω,f z y≠0) ∧
      ∃ M : ℝ,∀ z∈T,z∉K→∀ n : ℕ,u*n-M≤J n z:=by
  classical
  let B:=T∩⋂ y : Ω,{x | f x y.val=0}
  have hB : IsCompact B:=hT.inter_right (isClosed_iInter (fun y=>isClosed_eq (hf y.val) continuous_const))
  have hn (x : B) (y : Y) (hy : y∈Ω) : f x.val y=0:= mem_iInter.mp x.property.2 ⟨y,hy⟩
  choose O ho hx M hM using fun x : B=>h x.val x.property.1 (hn x)
  obtain ⟨S,hS⟩:=hB.elim_finite_subcover O ho (fun x hxb=>mem_iUnion.mpr ⟨⟨x,hxb⟩,hx ⟨x,hxb⟩⟩)
  let W:=⋃ i∈S,O i
  have hW : IsOpen W:=isOpen_biUnion (fun i _=>ho i)
  refine ⟨T \ W,hT.diff hW,diff_subset,?_,∑ i∈S,|M i|,?_⟩
  · intro x hX
    by_contra! hz
    exact hX.2 (hS ⟨hX.1,mem_iInter.mpr (fun y=>hz y.val y.property)⟩)
  · intro z hz hn n
    have hw : z∈W:=by by_contra h';exact hn ⟨hz,h'⟩
    obtain ⟨i,hi,hoi⟩:=mem_iUnion₂.mp hw
    have hbound : M i≤∑ j∈S,|M j|:=(le_abs_self _).trans (Finset.single_le_sum (fun j _=>abs_nonneg (M j)) hi)
    exact (sub_le_sub_left hbound _).trans (hM i z hoi hz n)
end MultiplicativeConvolutions.CompactWitnessDichotomy
