import FiniteContacts

/-! Section 6. The integrated estimates and the two implications on
finite-history price lists are inputs, together with the growth conditions. -/

open FiniteContacts MeasureTheory

#check paths_compact
#check Wall.from_one_contact
#check Wall.Replacement.locate
#check Wall.replacement_disjoint
#check Wall.Optimal.near_candidates
#check Wall.Optimal.far_candidates
#check firstEvent_summable
#check Charges.sumH
#check Charges.sumU
#check Integrated.bad_null

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {tree : Ω → Wall} {upper : ℝ}

example {pieces : ℕ → Set ℝ}
    (cover : ∀ c < upper, ∃ j, c ∈ pieces j)
    (hm : ∀ t, MeasurableSet (firstEvent tree t))
    (est : ∀ j, ∃ P, Integrated tree μ (pieces j) P)
    (levels : ∀ᵐ ω ∂μ, (tree ω).LevelInputs upper) :
    ∀ᵐ ω ∂μ,
      (∀ c < upper, (tree ω).Optimal c → (tree ω).Cutset c ∧ (tree ω).Switch upper c) ∧
      (∀ c < upper, (∃ x, (tree ω).Legal c x) → (tree ω).Switch upper c) :=
  ae_cutset_and_switch cover hm est levels
