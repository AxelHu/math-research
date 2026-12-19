import PeakFlat.DiscreteClockWords
import Mathlib.Topology.Algebra.Group.Basic

/-! A finite clock-zero fiber with discrete clock makes the entire
Hausdorff similarity image discrete. Thus density of the generated
subgroup really gives a finite signed word for each group element. -/
noncomputable section
namespace PeakFlat.DiscreteRotationGeneration
open Set Topology PeakFlat.DiscreteClockWords
variable {G I : Type*} [Group G]

theorem word_append (g : I → G) (u v : List (I⊕I)) :
    wordGroup g (u++v)=wordGroup g u*wordGroup g v := by
  induction u with
  | nil => simp [wordGroup]
  | cons i u ih =>
    cases i <;> simp only [List.cons_append,wordGroup,ih,mul_assoc]

def invertLetter (i : I⊕I) : I⊕I := i.elim Sum.inr Sum.inl

theorem singleton_word_inverse (g : I → G) (i : I⊕I) :
    wordGroup g [invertLetter i]=(wordGroup g [i])⁻¹ := by
  cases i <;> simp [wordGroup,invertLetter]

theorem word_inverse (g : I → G) (u : List (I⊕I)) :
    wordGroup g (u.reverse.map invertLetter)=(wordGroup g u)⁻¹ := by
  induction u with
  | nil => simp [wordGroup]
  | cons i u ih =>
    rw [List.reverse_cons,List.map_append,List.map_singleton,word_append,ih,singleton_word_inverse]
    cases i <;> simp [wordGroup,mul_inv_rev]

theorem wordGroup_mem_closure (g : I → G) {y : G}
    (h : y ∈ Subgroup.closure (range g)) : ∃ w, wordGroup g w=y := by
  induction h using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨i,rfl⟩ := hx
    exact ⟨[Sum.inl i],by simp [wordGroup]⟩
  | one => exact ⟨[],rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨v,rfl⟩ := hy
    exact ⟨u++v,word_append g _ _⟩
  | inv x _ hx =>
    obtain ⟨u,rfl⟩ := hx
    exact ⟨u.reverse.map invertLetter,word_inverse g u⟩

theorem discrete_of_finite_clock_fiber [TopologicalSpace G] [T1Space G] [IsTopologicalGroup G]
    (clk : G →* Multiplicative ℤ) [TopologicalSpace (Multiplicative ℤ)]
    [DiscreteTopology (Multiplicative ℤ)] (hClk : Continuous clk)
    (hFin : (clk ⁻¹' {1}).Finite) : DiscreteTopology G := by
  have h0 : IsOpen (clk ⁻¹' ({1} : Set (Multiplicative ℤ))) := (isOpen_discrete _).preimage hClk
  have hClosed : IsClosed ((clk ⁻¹' {1}) \ ({1}:Set G)) :=
    (hFin.subset Set.diff_subset).isClosed
  have hEq : (clk ⁻¹' {1}) \ ((clk ⁻¹' {1}) \ ({1}:Set G)) = ({1}:Set G) := by
    ext x
    by_cases hx : x=1
    · subst x
      simp
    · simp [hx]
  exact discreteTopology_iff_isOpen_singleton_one.mpr (hEq ▸ h0.sdiff hClosed)

theorem signed_words_from_dense_generation [TopologicalSpace G] [DiscreteTopology G]
    (g : I → G) (h : Dense (Subgroup.closure (range g) : Set G)) :
    ∀ x : G,∃ w,wordGroup g w=x := by
  intro x
  have hC : IsClosed (Subgroup.closure (range g) : Set G) := isClosed_discrete _
  have hx : x ∈ Subgroup.closure (range g) := by
    have H := h x
    rw [hC.closure_eq] at H
    exact H
  exact wordGroup_mem_closure g hx

#print axioms discrete_of_finite_clock_fiber
#print axioms signed_words_from_dense_generation
end PeakFlat.DiscreteRotationGeneration
