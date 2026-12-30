module
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Data.Fintype.Card

/-!
# Compression of power sums to the rank of a bundle
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Shift

open Finset

namespace PowerSums

universe u v

variable {R : Type*} [CommRing R]

/-- Invert the sums over principal upper sets without dividing by any
multiplicities. Only the finite induced order matters. -/
theorem upper_sets {β : Type*} [PartialOrder β] (G : AddSubgroup R)
    (s : Finset β) (w : β → R) [DecidableLE β]
    (h : ∀ i ∈ s, (∑ j ∈ s with i ≤ j, w j) ∈ G) :
    ∀ i ∈ s, w i ∈ G := by
  classical
  intro i hi
  induction hc : (s.filter (i ≤ ·)).card using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    let t := s.filter (i ≤ ·)
    have hit : i ∈ t := mem_filter.mpr ⟨hi, le_rfl⟩
    have tail : (∑ j ∈ t.erase i, w j) ∈ G := by
      apply G.sum_mem
      intro j hj
      obtain ⟨hne, hjt⟩ := mem_erase.mp hj
      obtain ⟨hjs, hij⟩ := mem_filter.mp hjt
      have lt : s.filter (j ≤ ·) ⊂ t := by
        refine ⟨?_, fun e => hne (le_antisymm ((mem_filter.mp (e hit)).2) hij)⟩
        intro k hk
        obtain ⟨hks, hjk⟩ := mem_filter.mp hk
        exact mem_filter.mpr ⟨hks, hij.trans hjk⟩
      exact ih _ ((card_lt_card lt).trans_eq hc) j hjs rfl
    have total : (∑ j ∈ t, w j) ∈ G := h i hi
    rw [← add_sum_erase t w hit] at total
    simpa using G.sub_mem total tail

variable {ι : Type v} {α : Type u} [Fintype ι] [Fintype α]

/-- The equalities forced on an assignment of factors to roots. -/
def pattern (f : ι → α) : Set (ι × ι) := {pair | f pair.1 = f pair.2}

def power (x : α → R) (j : ℕ) : R := ∑ a, x a ^ j

def weight (x : α → R) (d : ι → ℕ) (f : ι → α) : R :=
  ∏ i, x (f i) ^ d i

/-- The unrestricted expansion, including the empty family of roots. -/
lemma expand (x : α → R) (d : ι → ℕ) [DecidableEq ι] :
    ∏ i, power x (d i) = ∑ f : ι → α, weight x d f := by
  exact Fintype.prod_sum (κ := fun _ => α) (fun i a => x a ^ d i)

omit [Fintype ι] [Fintype α] in
lemma through_range (f g : ι → α) (h : pattern f ⊆ pattern g) :
    ∃ a : Set.range f → α, a ∘ Set.rangeFactorization f = g := by
  let r := Set.rangeFactorization f
  obtain ⟨s, hs⟩ := (show Function.Surjective r from
    Set.rangeFactorization_surjective).hasRightInverse
  refine ⟨g ∘ s, funext fun i => ?_⟩
  exact h (a := (s (r i), i)) (congrArg Subtype.val (hs (r i)))

/-- Summing over all assignments that identify a prescribed list of root
indices is exactly one product, indexed by the nonempty blocks. -/
lemma coarsen (x : α → R) (d : ι → ℕ) (f : ι → α)
    [DecidableEq ι] [DecidableEq α] [DecidableLE (Set (ι × ι))] :
    (∑ g : ι → α with pattern f ≤ pattern g, weight x d g) =
       ∏ j : Set.range f, power x (∑ i with Set.rangeFactorization f i = j, d i) := by
  classical
  let r := Set.rangeFactorization f
  let e := fun j => ∑ i with r i = j, d i
  have surj : Function.Surjective r := Set.rangeFactorization_surjective
  symm
  rw [expand x e]
  refine sum_bij (fun a _ => a ∘ r) ?_ ?_ ?_ ?_
  · intro a _
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    intro ij hij
    exact congrArg a (show r ij.1 = r ij.2 from Subtype.ext hij)
  · intro a _ b _ hab
    exact surj.injective_comp_right hab
  · intro g hg
    obtain ⟨a, ha⟩ := through_range f g (mem_filter.mp hg).2
    exact ⟨a, mem_univ _, ha⟩
  · intro a _
    unfold weight
    rw [← Finset.prod_fiberwise univ r (fun i => x ((a ∘ r) i) ^ d i)]
    refine prod_congr rfl fun j _ => ?_
    simp only [e, ← prod_pow_eq_pow_sum]
    refine prod_congr rfl fun i hi => ?_
    simp only [Function.comp_apply, (mem_filter.mp hi).2]

/-- Every test by an additive subgroup on products of at most the rank
many positive power sums of fixed total degree automatically holds for
arbitrarily long products of the same total degree. -/
theorem compress (x : α → R) (d : ι → ℕ) (hd : ∀ i, 0 < d i)
    (G : AddSubgroup R)
    (short : ∀ (κ : Type u) [Fintype κ] (e : κ → ℕ),
      Fintype.card κ ≤ Fintype.card α → (∀ j, 0 < e j) →
      ∑ j, e j = ∑ i, d i → (∏ j, power x (e j)) ∈ G) :
    (∏ i, power x (d i)) ∈ G := by
  classical
  let t := (univ : Finset (ι → α)).image pattern
  let w := fun p => ∑ g : ι → α with pattern g = p, weight x d g
  have each : ∀ p ∈ t, (∑ q ∈ t with p ≤ q, w q) ∈ G := by
    intro p hp
    obtain ⟨f, _, rfl⟩ := mem_image.mp hp
    let r := Set.rangeFactorization f
    let e := fun j => ∑ i with r i = j, d i
    have surj : Function.Surjective r := Set.rangeFactorization_surjective
    have eq : (∑ q ∈ t with pattern f ≤ q, w q) =
        ∑ g : ι → α with pattern f ≤ pattern g, weight x d g := by
      rw [← sum_fiberwise_of_maps_to (g := pattern) (t := t.filter (pattern f ≤ ·))
        (s := univ.filter (fun g : ι → α => pattern f ≤ pattern g))
        (fun g hg => mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ g), (mem_filter.mp hg).2⟩)
        (weight x d)]
      refine sum_congr rfl fun q hq => ?_
      unfold w
      refine sum_congr ?_ fun _ _ => rfl
      ext g
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨h.symm ▸ (mem_filter.mp hq).2, h⟩, fun h => h.2⟩
    rw [eq]
    erw [coarsen x d f]
    apply short (Set.range f) e (Fintype.card_subtype_le _)
    · intro j
      obtain ⟨i, rfl⟩ := surj j
      have hs : i ∈ univ.filter (fun k => r k = r i) :=
        mem_filter.mpr ⟨mem_univ _, rfl⟩
      unfold e
      rw [← add_sum_erase _ d hs]
      exact Nat.add_pos_left (hd i) _
    · exact Finset.sum_fiberwise univ r d
  rw [expand, ← Finset.sum_fiberwise_of_maps_to
    (s := (univ : Finset (ι → α))) (g := pattern) (t := t)
    (fun i hi => mem_image_of_mem _ hi) (weight x d)]
  exact G.sum_mem (upper_sets G t w each)

end PowerSums

end Shift

end
end CommutingLifts
