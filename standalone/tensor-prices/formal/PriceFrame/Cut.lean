module
public import PriceFrame.Packing

@[expose] public section

/-!
# Exact budget for deleted coordinates and surviving rank

If the code has dimension r, the deleted set P and the projected
dimension k can be chosen with |P| + 2 k ≤ 2 r. The two surviving
information sets each have cardinality k.
-/

namespace PhasePrices.Frame

noncomputable section
open Finset Module Submodule

variable {F I : Type*} [Field F] [Fintype I] [DecidableEq I] {R : Submodule F (I → F)}

def restrictTo (F : Type*) [Field F] (Q : Finset I) :
    (I → F) →ₗ[F] (Q → F) :=
  LinearMap.funLeft F F (fun i : Q => i.val)

def puncture (R : Submodule F (I → F)) (Q : Finset I) := R.map (restrictTo F Q)

def inside (A Q : Finset I) := A.subtype (· ∈ Q)

omit [Fintype I] in
lemma Free.inside {A : Finset I} (ha : Free R A) (Q : Finset I) :
    Free (puncture R Q) (inside A Q) := by
  intro t
  obtain ⟨v, hv, he⟩ := ha (fun i => if hi : i ∈ Q then t ⟨i,hi⟩ else 0)
  refine ⟨restrictTo F Q v, mem_map.mpr ⟨v,hv,rfl⟩,?_⟩
  exact fun i hi => (he i (mem_subtype.mp hi)).trans (dite_eq_left i.property)

lemma detects_first (A B : Finset I) :
    Detects (puncture R (available R A B)) (inside A (available R A B)) := by
  intro v hv hzero
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
  have hz : ∀ i ∈ A ∩ available R A B, x i = 0 := by
    intro i hi
    obtain ⟨ha, hq⟩ := mem_inter.mp hi
    exact hzero ⟨i,hq⟩ (mem_subtype.mpr ha)
  exact funext fun i => detects_available hx hz i i.property

omit [Fintype I] in
lemma inside_card (A Q : Finset I) : (inside A Q).card = (A ∩ Q).card := by
  rw [inside, card_subtype]
  congr 1

omit [Fintype I] in
lemma packing_card {A B : Finset I} (hs : Disjoint A B) (Q : Finset I) :
    ((A ∪ B) \ Q).card + ((inside A Q).card + (inside B Q).card) = A.card + B.card := by
  have hsplit : (A ∪ B) ∩ Q = (A ∩ Q) ∪ (B ∩ Q) := by
    ext
    simp [or_and_right]
  have hp := card_sdiff_add_card_inter (A ∪ B) Q
  rw [hsplit, card_union_of_disjoint (hs.mono inter_subset_left inter_subset_left),
    card_union_of_disjoint hs, ← inside_card, ← inside_card] at hp
  exact hp

/-- Every puncturing bounds the total size of disjoint free sets. -/
lemma free_bound {A B : Finset I} (ha : Free R A) (hb : Free R B) (hs : Disjoint A B)
    (Q : Finset I) :
    A.card + B.card ≤ Qᶜ.card + 2 * finrank F (puncture R Q) := by
  rw [← packing_card hs Q, two_mul]
  exact Nat.add_le_add (card_le_card (fun _ hi => mem_compl.mpr (mem_sdiff.mp hi).2))
    (Nat.add_le_add (ha.inside Q).card_le (hb.inside Q).card_le)

/-- The two-copy linear matroid union formula, with the minimizing
set constructed by finite exchange paths. -/
theorem Packing.exact {A B : Finset I} (h : Packing R A B) :
    let Q := available R A B
    Qᶜ.card + 2 * finrank F (puncture R Q) = A.card + B.card := by
  intro Q
  have hl : Detects (puncture R Q) (inside A Q) := detects_first A B
  have hr : Detects (puncture R Q) (inside B Q) := by
    unfold Q
    rw [available_swap]
    exact detects_first B A
  have ha := le_antisymm (h.first.inside Q).card_le hl.le_card
  have hb := le_antisymm (h.second.inside Q).card_le hr.le_card
  have hs : Qᶜ ⊆ A ∪ B := by
    intro i hi
    by_contra hn
    have hn' : i ∉ A ∧ i ∉ B := by simpa [not_or] using hn
    exact mem_compl.mp hi (mem_available.mpr ⟨A,B,.start h,hn'⟩)
  have he : (A ∪ B) \ Q = Qᶜ := by
    ext i
    simp only [mem_sdiff, mem_compl]
    exact ⟨And.right,fun hi => ⟨hs (mem_compl.mpr hi),hi⟩⟩
  have hp := packing_card h.sep Q
  rw [he,ha,hb,← two_mul] at hp
  exact hp

theorem two_sets_iff (R : Submodule F (I → F)) :
    (∃ A B, Free R A ∧ Free R B ∧ Disjoint A B ∧
      A.card = finrank F R ∧ B.card = finrank F R) ↔
    ∀ Q : Finset I, 2 * finrank F R ≤ Qᶜ.card + 2 * finrank F (puncture R Q) := by
  constructor
  · rintro ⟨A,B,hA,hB,hs,ha,hb⟩ Q
    have hh := free_bound hA hB hs Q
    rwa [ha,hb,← two_mul] at hh
  intro hc
  obtain ⟨A,B,h⟩ := exists_packing R
  have he := hc (available R A B)
  rw [h.exact] at he
  have ha := h.first.card_le
  have hb := h.second.card_le
  exact ⟨A,B,h.first,h.second,h.sep,by omega,by omega⟩

/-- A retained coordinate set and two disjoint bases of its projection. -/
structure Cut (R : Submodule F (I → F)) where
  Q : Finset I
  left : Finset Q
  right : Finset Q
  sep : Disjoint left right
  first : Detects (puncture R Q) left
  second : Detects (puncture R Q) right
  size_left : left.card = finrank F (puncture R Q)
  size_right : right.card = finrank F (puncture R Q)
  budget : Qᶜ.card + 2 * left.card ≤ 2 * finrank F R

def Packing.cut {A B : Finset I} (h : Packing R A B) : Cut R := by
  let Q := available R A B
  have hl : Detects (puncture R Q) (inside A Q) := detects_first A B
  have hr : Detects (puncture R Q) (inside B Q) := by
    unfold Q
    rw [available_swap]
    exact detects_first B A
  have ha := le_antisymm (h.first.inside Q).card_le hl.le_card
  have hb := le_antisymm (h.second.inside Q).card_le hr.le_card
  refine ⟨Q,inside A Q,inside B Q,?_,hl,hr,ha,hb,?_⟩
  · exact disjoint_left.mpr fun _ hi hj =>
      disjoint_left.mp h.sep (mem_subtype.mp hi) (mem_subtype.mp hj)
  rw [ha]
  have hp : Qᶜ.card + 2 * finrank F (puncture R Q) = A.card + B.card := h.exact
  have h1 := h.first.card_le
  have h2 := h.second.card_le
  omega

/-- A puncturing construction over an arbitrary field, including
the zero code and codes supported on fewer than two coordinates. -/
def chooseCut (R : Submodule F (I → F)) : Cut R :=
  ((exists_packing R).choose_spec.choose_spec).cut

end
end PhasePrices.Frame
