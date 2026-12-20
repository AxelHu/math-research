import DependentRotations.WeakClosedHaar
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-!
# Positive words and equal-count commutators

All moves are ratios of two positive words. Their individual count vectors
agree and the ratio belongs to the prescribed subgroup. At this stage
the lengths of distinct pairs are allowed to differ.
-/

noncomputable section
namespace DependentRotations.Mixing
open Set
open scoped commutatorElement

variable {K α : Type*} [Group K]

theorem wordValue_append (v : α → K) (u w : List α) :
    wordValue v (u ++ w) = wordValue v u * wordValue v w := by
  simp only [wordValue, List.map_append, List.prod_append]

theorem generated_positive (v : α → K) :
    (Submonoid.closure (Set.range v) : Set K) ⊆ Set.range (wordValue v) := by
  intro x hx
  induction hx using Submonoid.closure_induction with
  | mem y hy =>
    obtain ⟨a,rfl⟩ := hy
    exact ⟨[a],by simp [wordValue]⟩
  | one => exact ⟨[],rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u,rfl⟩ := hx
    obtain ⟨w,rfl⟩ := hy
    exact ⟨u ++ w,wordValue_append v u w⟩

def rawRatio (v : α → K) (p : List α × List α) :=
  (wordValue v p.1)⁻¹ * wordValue v p.2

variable [DecidableEq α]

def validRatio (H : Subgroup K) (v : α → K) (p : List α × List α) : Prop :=
  p.1.length = p.2.length ∧ counts p.1 = counts p.2 ∧ rawRatio v p ∈ H

def basicRatios (H : Subgroup K) (v : α → K) : Set K :=
  {x | ∃ p, validRatio H v p ∧ rawRatio v p = x}

def swapped (x y : K) := (x*y)⁻¹ * (y*x)

theorem swapped_identity (x y : K) : swapped x y = ⁅y⁻¹,x⁻¹⁆ := by
  simp only [swapped, commutatorElement_def, mul_inv_rev, inv_inv, mul_assoc]

theorem swapped_words {A H : Subgroup K} (h : ⁅A,A⁆ ≤ H) (v : α → K) (u w : List α)
    (hu : wordValue v u ∈ A) (hw : wordValue v w ∈ A) :
    swapped (wordValue v u) (wordValue v w) ∈ basicRatios H v := by
  have he : rawRatio v (u ++ w,w ++ u) = swapped (wordValue v u) (wordValue v w) := by
    simp only [rawRatio, swapped, wordValue_append]
  refine ⟨(u ++ w,w ++ u),⟨?_,?_,?_⟩,he⟩
  · simp only [List.length_append, add_comm]
  · funext i
    simp only [counts, List.count_append, add_comm]
  · rw [he, swapped_identity]
    exact h (Subgroup.commutator_mem_commutator (A.inv_mem hw) (A.inv_mem hu))

variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]

omit [DecidableEq α] in
theorem positive_dense {v : α → K}
    (hd : Dense (Subgroup.closure (Set.range v) : Set K)) :
    Dense (Set.range (wordValue v)) :=
  (dense_submonoidClosure_iff_subgroupClosure.mpr hd).mono (generated_positive v)

theorem commutators_dense {A H : Subgroup K} (hop : IsOpen (A : Set K)) (h : ⁅A,A⁆ ≤ H)
    {v : α → K} (hd : Dense (Subgroup.closure (Set.range v) : Set K)) :
    ⁅A,A⁆ ≤ (Subgroup.closure (basicRatios H v)).topologicalClosure := by
  let P := (A : Set K) ∩ Set.range (wordValue v)
  have hP {x : K} (hx : x ∈ A) : x ∈ closure P :=
    hop.inter_closure ⟨hx,positive_dense hd x⟩
  let f := fun p : K × K => swapped p.1 p.2
  have hc : Continuous f := (continuous_fst.mul continuous_snd).inv.mul
    (continuous_snd.mul continuous_fst)
  have ht : MapsTo f (P ×ˢ P) (basicRatios H v) := by
    rintro ⟨x,y⟩ ⟨⟨hx,u,hu⟩,⟨hy,w,hw⟩⟩
    change wordValue v u = x at hu
    change wordValue v w = y at hw
    subst x y
    exact swapped_words h v u w hx hy
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  have hxy : (y⁻¹,x⁻¹) ∈ closure (P ×ˢ P) := by
    rw [closure_prod_eq]
    exact ⟨hP (A.inv_mem hy),hP (A.inv_mem hx)⟩
  have hm := map_mem_closure hc hxy ht
  change swapped y⁻¹ x⁻¹ ∈ _ at hm
  rw [swapped_identity, inv_inv, inv_inv] at hm
  exact closure_mono Subgroup.subset_closure hm

theorem products_dense {A H : Subgroup K} (hop : IsOpen (A : Set K))
    (hl : ⁅A,A⁆ ≤ H) (hu : H ≤ (⁅A,A⁆ : Subgroup K).topologicalClosure)
    {v : α → K} (hd : Dense (Subgroup.closure (Set.range v) : Set K)) :
    (H : Set K) ⊆ closure (Submonoid.closure (basicRatios H v) : Set K) := by
  rw [closure_submonoidClosure_eq_closure_subgroupClosure]
  exact hu.trans ((⁅A,A⁆ : Subgroup K).topologicalClosure_minimal
    (commutators_dense hop hl hd) (Subgroup.isClosed_topologicalClosure _))

end DependentRotations.Mixing
