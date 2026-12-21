import JointRank.BasisFlags
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Uniform bounds from small evaluations on generators

Fix one family of subspaces and a finite test set. A single constant
works for all subsets of factors, all nonnegative tolerance levels, and
all linear functionals. Approximate smallness now suffices to force a
strict rank drop when a tested vector has a sufficiently large value.
-/

open Finset Module Submodule

noncomputable section

namespace JointRank

variable {K E A : Type*} [NormedField K] [AddCommGroup E] [Module K E]

/-- A pointwise inequality for all covectors and all tolerances. -/
def Controlled (K : Type*) [NormedField K] {E : Type*} [AddCommGroup E] [Module K E]
    (G : Set E) (x : E) (C : ℝ) : Prop :=
  ∀ (ξ : E →ₗ[K] K) (δ : ℝ), 0 ≤ δ → (∀ g ∈ G, ‖ξ g‖ ≤ δ) → ‖ξ x‖ ≤ C * δ

theorem control_of_span {G : Set E} {x : E} (hx : x ∈ span K G) :
    ∃ C : ℝ, 0 ≤ C ∧ Controlled K G x C := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    exact ⟨1, zero_le_one, fun ξ δ _ hg => by rw [one_mul]; exact hg x hx⟩
  | zero =>
    exact ⟨0, le_rfl, fun ξ δ _ _ => by simp⟩
  | add x y _ _ h1 h2 =>
    obtain ⟨C, hC, hcx⟩ := h1
    obtain ⟨D, hD, hdy⟩ := h2
    refine ⟨C + D, add_nonneg hC hD, ?_⟩
    intro ξ δ hδ hg
    rw [map_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (hcx ξ δ hδ hg) (hdy ξ δ hδ hg))
  | smul a x _ h =>
    obtain ⟨C, hC, hcx⟩ := h
    refine ⟨‖a‖ * C, mul_nonneg (norm_nonneg _) hC, ?_⟩
    intro ξ δ hδ hg
    rw [map_smul, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hcx ξ δ hδ hg) (norm_nonneg _)

def tests (G : A → Set E) (J : Finset A) : Set E := ⋃ i ∈ J, G i

theorem output_le_tests {V : A → Submodule K E} {G : A → Set E}
    (hg : ∀ i, V i ≤ span K (G i)) (J : Finset A) :
    outputTable V J ≤ span K (tests G J) := by
  apply Finset.sup_le
  intro i hi
  apply (hg i).trans
  exact span_mono (fun _ h => Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨hi, h⟩⟩)

/-- The constant is selected before the subset, vector, covector and tolerance. -/
structure TestBound (V : A → Submodule K E) (G : A → Set E) (H : Set E) (C : ℝ) : Prop where
  one_le : 1 ≤ C
  estimate : ∀ J : Finset A, ∀ y ∈ H, y ∈ outputTable V J → Controlled K (tests G J) y C

variable {V : A → Submodule K E} {G : A → Set E} {H : Set E} {C : ℝ}

theorem testBound_exists [Fintype A] (hg : ∀ i, V i ≤ span K (G i)) (hH : H.Finite) :
    ∃ C : ℝ, TestBound V G H C := by
  classical
  have aux : ∀ z : Finset A × E, ∃ c : ℝ,
      z.2 ∈ outputTable V z.1 → Controlled K (tests G z.1) z.2 c := by
    intro z
    by_cases hz : z.2 ∈ outputTable V z.1
    · obtain ⟨c, _, hc⟩ := control_of_span (output_le_tests hg _ hz)
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose c hc using aux
  have hf : (Set.univ ×ˢ H : Set (Finset A × E)).Finite := Set.finite_univ.prod hH
  obtain ⟨C, hC⟩ := (hf.image c).bddAbove
  refine ⟨max 1 C, le_max_left _ _, ?_⟩
  intro J y hy hym ξ δ hδ htest
  have hle : c (J, y) ≤ C := hC (Set.mem_image_of_mem c ⟨Set.mem_univ _, hy⟩)
  exact (hc (J, y) hym ξ δ hδ htest).trans
    (mul_le_mul_of_nonneg_right (hle.trans (le_max_right _ _)) hδ)

theorem TestBound.apply (hc : TestBound V G H C) {J : Finset A} {y : E}
    (hy : y ∈ H) (hm : y ∈ outputTable V J) (ξ : E →ₗ[K] K) {δ : ℝ}
    (hδ : 0 ≤ δ) (htest : ∀ i ∈ J, ∀ g ∈ G i, ‖ξ g‖ ≤ δ) :
    ‖ξ y‖ ≤ C * δ := by
  refine hc.estimate J y hy hm ξ δ hδ ?_
  intro g hg
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hg
  obtain ⟨hj, h⟩ := Set.mem_iUnion.mp hi
  exact htest i hj g h

/-- The annular rank drop follows from a strict separation of observed sizes.
No exact vanishing on the smaller generators is needed. -/
theorem TestBound.proper [FiniteDimensional K E] (hc : TestBound V G H C)
    (J : Finset A) (ξ : E →ₗ[K] K) {δ : ℝ} (hδ : 0 ≤ δ)
    (htest : ∀ i ∈ J, ∀ g ∈ G i, ‖ξ g‖ ≤ δ)
    (hlarge : ∃ y ∈ H, C * δ < ‖ξ y‖) :
    partialRank V J < finrank K E := by
  obtain ⟨y, hy, hpeak⟩ := hlarge
  have hlt : outputTable V J < ⊤ := by
    apply lt_top_iff_ne_top.mpr
    intro he
    have hm : y ∈ outputTable V J := he.symm ▸ (show y ∈ (⊤ : Submodule K E) from mem_top)
    exact (not_lt.mpr (hc.apply hy hm ξ hδ htest)) hpeak
  simpa only [finrank_top] using Submodule.finrank_lt_finrank_of_lt hlt

variable [Fintype A]

/-- The closed sublevel set immediately after reaching w. -/
def through (u : A → ℝ) (w : ℝ) : Finset A :=
  univ.filter (fun i => u i ≤ w)

theorem after_width (u : A → ℝ) {w L : ℝ} (hw : w < L) :
    ∃ y, w < y ∧ y ≤ L ∧ realRemoved u y = through u w := by
  let S := (insert L (univ.image u)).filter (fun x => w < x)
  have hs : S.Nonempty := ⟨L, mem_filter.mpr ⟨mem_insert_self _ _, hw⟩⟩
  obtain ⟨y, hy, he⟩ := exists_mem_eq_inf' hs id
  have hmin : ∀ z ∈ S, y ≤ z := by
    intro z hz
    have hz' : S.inf' hs id ≤ z := inf'_le id hz
    rw [he] at hz'
    exact hz'
  have hwy := (mem_filter.mp hy).2
  refine ⟨y, hwy, hmin L (mem_filter.mpr ⟨mem_insert_self _ _, hw⟩), ?_⟩
  ext i
  simp only [realRemoved, through, mem_filter, mem_univ, true_and]
  constructor
  · intro hi
    by_contra! h
    have him : u i ∈ S :=
      mem_filter.mpr ⟨mem_insert_of_mem (mem_image_of_mem _ (mem_univ i)), h⟩
    exact (not_lt.mpr (hmin _ him)) hi
  · exact fun hi => lt_of_le_of_lt hi hwy

theorem basisWidth_mem_through {F : Set E} {M : Finset A → Submodule K E}
    (hM : Monotone M) {u : A → ℝ} {L : ℝ} (hL : 0 ≤ L) (v : F)
    (hw : basisWidth M u L F v < L) :
    (v : E) ∈ M (through u (basisWidth M u L F v)) := by
  obtain ⟨y, hwy, hyL, he⟩ := after_width u hw
  have hy : y ∈ Set.Ioc 0 L := ⟨(basisWidth_bounds M u hL F v).1.trans_lt hwy, hyL⟩
  rw [← he]
  exact (basisWidth_lt hM hy v).mp hwy

section VectorBounds

variable {u : A → ℝ} {L : ℝ} {X : Type*} [AddCommGroup X] [Module K X]
  {ξ : E →ₗ[K] K} {f : ℝ → ℝ}

theorem TestBound.at_width (hc : TestBound V G H C) {w : ℝ} (hw : w ∈ Set.Icc 0 L)
    {y : E} (hy : y ∈ H) (hmem : w < L → y ∈ outputTable V (through u w))
    (hf : Monotone f) (h0 : 0 ≤ f 0)
    (htest : ∀ i, u i < L → ∀ g ∈ G i, ‖ξ g‖ ≤ f (u i))
    (htop : ‖ξ y‖ ≤ C * f L) :
    ‖ξ y‖ ≤ C * f w := by
  rcases hw.2.eq_or_lt with he | h
  · rwa [he]
  apply hc.apply hy (hmem h) ξ (h0.trans (hf hw.1))
  intro i hi g hg
  have hi' := (mem_filter.mp hi).2
  exact (htest i (hi'.trans_lt h) g hg).trans (hf hi')

/-- Evaluate a true output vector at its width, including tied events. -/
theorem TestBound.output_at_width (hc : TestBound V G H C)
    {F : Set E} (hF : F ⊆ H) (v : F) (hL : 0 ≤ L) (hf : Monotone f) (h0 : 0 ≤ f 0)
    (htest : ∀ i, u i < L → ∀ g ∈ G i, ‖ξ g‖ ≤ f (u i))
    (htop : ∀ y ∈ H, ‖ξ y‖ ≤ C * f L) :
    ‖ξ (v : E)‖ ≤ C * f (basisWidth (outputTable V) u L F v) := by
  have hv := hF v.property
  exact hc.at_width (basisWidth_bounds _ _ hL _ _) hv
    (basisWidth_mem_through (outputTable_mono V) hL v) hf h0 htest (htop _ hv)

/-- Evaluate T of a true input vector at its width. -/
theorem TestBound.input_at_width (hc : TestBound V G H C)
    (T : X →ₗ[K] E) {F : Set X} (hF : T '' F ⊆ H) (v : F) (hL : 0 ≤ L)
    (hf : Monotone f) (h0 : 0 ≤ f 0)
    (htest : ∀ i, u i < L → ∀ g ∈ G i, ‖ξ g‖ ≤ f (u i))
    (htop : ∀ y ∈ H, ‖ξ y‖ ≤ C * f L) :
    ‖ξ (T (v : X))‖ ≤ C * f (basisWidth (inputTable V T) u L F v) := by
  have hv := hF (Set.mem_image_of_mem T v.property)
  exact hc.at_width (basisWidth_bounds _ _ hL _ _) hv
    (basisWidth_mem_through (inputTable_mono V T) hL v) hf h0 htest (htop _ hv)

/-- Uniform approximate annular test at any truncation level. -/
theorem TestBound.proper_below [FiniteDimensional K E] (hc : TestBound V G H C)
    (hf : Monotone f) (h0 : 0 ≤ f 0) (hL : 0 ≤ L)
    (htest : ∀ i, u i < L → ∀ g ∈ G i, ‖ξ g‖ ≤ f (u i))
    (hpeak : ∃ y ∈ H, C * f L < ‖ξ y‖) :
    partialRank V (realRemoved u L) < finrank K E := by
  apply hc.proper _ ξ (h0.trans (hf hL)) _ hpeak
  intro i hi g hg
  have hi' := (mem_filter.mp hi).2
  exact (htest i hi' g hg).trans (hf hi'.le)

end VectorBounds

end JointRank
