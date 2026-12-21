import CutOverlaps.Refinements

/-! A strict refinement increases the number of realized labels.
This accounts for every ambiguity error without requiring a bound
on the index of the last refinement. -/

noncomputable section
open Set MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Tower

variable {A : Type*} {n : ℕ} {B : ℕ → Type*} (q : Tower A n B)

def splits (i : ℕ) : Prop :=
  ∃ x y, q.label i x = q.label i y ∧ q.label (i+1) x ≠ q.label (i+1) y

def coarse (i : ℕ) (z : range (q.label (i+1))) : range (q.label i) :=
  ⟨q.label i (Classical.choose z.property),mem_range_self _⟩

def tag (i : ℕ) (x : Word A n) : range (q.label i) := ⟨q.label i x,mem_range_self x⟩

theorem coarse_tag (i : ℕ) (x : Word A n) :
    q.coarse i (q.tag (i+1) x) = q.tag i x :=
  Subtype.ext (q.refines i _ _ (Classical.choose_spec (q.tag (i+1) x).property))

theorem onto (i : ℕ) : Function.Surjective (q.coarse i) := by
  rintro ⟨_,x,rfl⟩
  exact ⟨_,q.coarse_tag i x⟩

theorem collapse {i : ℕ} (h : q.splits i) : ¬ Function.Injective (q.coarse i) := by
  obtain ⟨x,y,hc,hf⟩ := h
  intro inj
  have e : q.tag i x = q.tag i y := Subtype.ext hc
  have d : q.coarse i (q.tag (i+1) x) = q.coarse i (q.tag (i+1) y) := by
    rw [coarse_tag,coarse_tag,e]
  exact hf (congrArg Subtype.val (inj d))

variable [Fintype A]

def count (i : ℕ) := Fintype.card (range (q.label i))

theorem count_mono : Monotone q.count :=
  monotone_nat_of_le_succ fun i => Fintype.card_le_of_surjective _ (q.onto i)

theorem count_jump {i : ℕ} (h : q.splits i) : q.count i < q.count (i+1) :=
  Fintype.card_lt_of_surjective_not_injective _ (q.onto i) (q.collapse h)

theorem count_le (i : ℕ) : q.count i ≤ (Fintype.card A)^n := by
  exact (Fintype.card_range_le (q.label i)).trans_eq (by simp [Word])

theorem distinct {i j : ℕ} (h : q.splits i) (e : i < j) : q.count i < q.count j :=
  (q.count_jump h).trans_le (q.count_mono e)

theorem strict_count (t : Finset ℕ) (ht : ∀ i ∈ t, q.splits i) :
    t.card ≤ (Fintype.card A)^n := by
  have small : ∀ i ∈ t, q.count i < (Fintype.card A)^n :=
    fun i h => (q.count_jump (ht i h)).trans_le (q.count_le (i+1))
  let f : t → Fin ((Fintype.card A)^n) := fun i => ⟨q.count i,small _ i.property⟩
  have inj : Function.Injective f := by
    intro i j e
    have h : q.count i = q.count j := congrArg Fin.val e
    apply Subtype.ext
    rcases lt_trichotomy i.val j.val with u|u|u
    · exact ((q.distinct (ht _ i.property) u).ne h).elim
    · exact u
    · exact ((q.distinct (ht _ j.property) u).ne h.symm).elim
  simpa using Fintype.card_le_of_injective _ inj

end CutOverlaps.Tower
