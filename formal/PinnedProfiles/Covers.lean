import PinnedProfiles.Reach

/-! A variable-cost covering tree on labelled points, with arbitrary overlaps. -/

noncomputable section
open Finset SpreadProjections
open scoped Classical

namespace PinnedProfiles


variable {I : Type*}

/-- The nodes at one depth need neither be disjoint nor be nested. A parent
has a local cover by children whose own covers are charged at the next step. -/
def Covered (S A : Finset I) (child : I → Finset I) (B : ℝ) : Prop :=
  ∃ t : Finset I, t ⊆ S ∧ (t.card : ℝ) ≤ B ∧ A ⊆ t.biUnion child

theorem Covered.size {S A : Finset I} {child : I → Finset I} {B M : ℝ}
    (h : Covered S A child B) (hm : 0 ≤ M)
    (hk : ∀ a ∈ S, ((child a).card : ℝ) ≤ M) : (A.card : ℝ) ≤ B * M := by
  obtain ⟨t,ht,hc,hs⟩ := h
  exact (union_card hs (fun i hi => hk i (ht hi))).trans
    (mul_le_mul_of_nonneg_right hc hm)

theorem cover_depth (S : Finset I) (A : ℕ → I → Finset I)
    (K : ℕ → ℝ) {M : ℝ} {n : ℕ} (hm : 0 ≤ M)
    (hk : ∀ j < n, 0 ≤ K j)
    (hstep : ∀ j < n, ∀ i ∈ S, Covered S (A j i) (A (j+1)) (K j))
    (ht : ∀ i ∈ S, ((A n i).card : ℝ) ≤ M) :
    ∀ i ∈ S, ((A 0 i).card : ℝ) ≤ (∏ j ∈ range n, K j)*M := by
  induction n generalizing A K with
  | zero => simpa using ht
  | succ n ih =>
    have hh := ih (fun j => A (j+1)) (fun j => K (j+1))
      (fun j hj => hk (j+1) (Nat.succ_lt_succ hj))
      (fun j hj => hstep (j+1) (Nat.succ_lt_succ hj)) ht
    have hp : 0 ≤ ∏ j ∈ range n, K (j+1) :=
      prod_nonneg fun _ hj => hk _ (Nat.succ_lt_succ (mem_range.mp hj))
    intro i hi
    refine ((hstep 0 (Nat.zero_lt_succ n) i hi).size (mul_nonneg hp hm) hh).trans_eq ?_
    rw [prod_range_succ']
    ring

theorem cover_card (S : Finset I) (A : ℕ → I → Finset I)
    (K : ℕ → ℝ) {B M : ℝ} {n : ℕ} (hm : 0 ≤ M)
    (hk : ∀ j < n, 0 ≤ K j)
    (hr : Covered S S (A 0) B)
    (hs : ∀ j < n, ∀ i ∈ S, Covered S (A j i) (A (j+1)) (K j))
    (ht : ∀ i ∈ S, ((A n i).card : ℝ) ≤ M) :
    (S.card : ℝ) ≤ B * ((∏ j ∈ range n, K j)*M) :=
  hr.size (mul_nonneg (prod_nonneg (fun _ hj => hk _ (mem_range.mp hj))) hm)
    (cover_depth S A K hm hk hs ht)

/-- A ball of radius r divided into arbitrary balls of radius t may be
re-centred at actual labels with a factor two in the smaller radius. -/
def localBall {X : Type*} [PseudoMetricSpace X] (S : Finset I) (z : I → X)
    (r : ℝ) (i : I) : Finset I := S.filter fun j => dist (z j) (z i) ≤ r

theorem recenter {X : Type*} [PseudoMetricSpace X] (S A : Finset I) (z : I → X)
    (hA : A ⊆ S) (r : ℝ) (centres : Finset X)
    (hc : ∀ i ∈ A, ∃ x ∈ centres, dist (z i) x ≤ r) :
    Covered S A (localBall S z (2*r)) centres.card := by
  let U := centres.filter fun x => ∃ i ∈ A, dist (z i) x ≤ r
  have hx (x : U) : ∃ i ∈ A, dist (z i) x.val ≤ r := (mem_filter.mp x.property).2
  choose t ht hd using hx
  let V := univ.image t
  refine ⟨V,?_,?_,?_⟩
  · intro i hi
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    exact hA (ht x)
  · have h := (card_image_le (s := univ) (f := t)).trans
      (show (univ : Finset U).card ≤ centres.card by
        rw [card_univ, Fintype.card_coe]
        exact card_filter_le _ _)
    exact_mod_cast h
  · intro i hi
    obtain ⟨x,hx,hxi⟩ := hc i hi
    let y : U := ⟨x,mem_filter.mpr ⟨hx,i,hi,hxi⟩⟩
    refine mem_biUnion.mpr ⟨t y,mem_image_of_mem t (mem_univ y),
      mem_filter.mpr ⟨hA hi,?_⟩⟩
    have hy : dist (z (t y)) x ≤ r := hd y
    linarith [dist_triangle_right (z i) (z (t y)) x]

end PinnedProfiles
