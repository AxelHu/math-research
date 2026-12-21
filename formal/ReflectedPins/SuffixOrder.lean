import ReflectedPins.LowCount

/-! The number of later marked points is an exact reverse numbering, including at gaps. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

namespace Threshold

variable (S : Finset ℕ) {u b l : ℕ}

def later (u : ℕ) := (S.filter (u < ·)).card
def recent (l : ℕ) := S.filter (fun b => later S b < l)

theorem later_lt (hu : u ∈ S) : later S u < S.card := by
  exact card_lt_card ⟨filter_subset _ _,fun h => lt_irrefl _ (mem_filter.mp (h hu)).2⟩

theorem later_anti (hb : b ∈ S) (hu : u < b) : later S b < later S u := by
  apply card_lt_card
  constructor
  · intro v hv
    obtain ⟨hv,h⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨hv,hu.trans h⟩
  · intro h
    exact lt_irrefl b (mem_filter.mp (h (mem_filter.mpr ⟨hb,hu⟩))).2

theorem later_inj : Set.InjOn (later S) S := by
  intro u hu b hb he
  rcases lt_trichotomy u b with h|h|h
  · exact False.elim ((later_anti S hb h).ne he.symm)
  · exact h
  · exact False.elim ((later_anti S hu h).ne he)

theorem later_image : S.image (later S) = range S.card := by
  apply eq_of_subset_of_card_le
  · intro j hj
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (later_lt S hu)
  · rw [card_image_iff.mpr (later_inj S),card_range]

theorem later_sum (f : ℕ → ℝ) :
    ∑ u ∈ S, f (later S u) = ∑ j ∈ range S.card, f j := by
  rw [←sum_image (later_inj S),later_image]

theorem recent_card (hl : l ≤ S.card) : (recent S l).card = l := by
  have he : (recent S l).image (later S) = range l := by
    ext j
    constructor
    · intro hj
      obtain ⟨u,hu,rfl⟩ := mem_image.mp hj
      exact mem_range.mpr (mem_filter.mp hu).2
    · intro hj
      have h : j ∈ S.image (later S) := by
        rw [later_image]
        exact mem_range.mpr ((mem_range.mp hj).trans_le hl)
      obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨u,mem_filter.mpr ⟨hu,mem_range.mp hj⟩,rfl⟩
  have hi := (later_inj S).mono (s₁:=(recent S l : Set ℕ)) (fun _ hu => (mem_filter.mp hu).1)
  exact (card_image_iff.mpr hi).symm.trans ((congrArg card he).trans (card_range l))

theorem recent_later (hu : u ∈ S) (hl : l ≤ S.card) :
    ((recent S l).filter (u < ·)).card = min (later S u) l := by
  rcases le_total (later S u) l with h|h
  · have he : (recent S l).filter (u < ·) = S.filter (u < ·) := by
      ext b
      simp only [recent,mem_filter]
      exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,(later_anti S t.1 t.2).trans_le h⟩,t.2⟩⟩
    rw [he,min_eq_left h]
    rfl
  · have he : (recent S l).filter (u < ·) = recent S l := by
      apply filter_true_of_mem
      intro b hb
      have hh := (mem_filter.mp hb).2.trans_le h
      rcases lt_trichotomy b u with ht|rfl|ht
      · exact False.elim ((later_anti S hu ht).not_ge hh.le)
      · exact False.elim (lt_irrefl _ hh)
      · exact ht
    rw [he,min_eq_right h,recent_card S hl]

end Threshold

end ReflectedPins
