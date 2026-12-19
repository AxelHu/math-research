import LinearRate.Strip

/-! The crossing event splits into disjoint two-point blocks. Each middle
mass is reduced by the product of the two masses in its own block. -/

noncomputable section

namespace LinearRate.Strip

open AnalyticSpectrum.Uncross MeasureTheory Finset

variable (d : ℕ)

def cell (i : Fin (d/2)) : Set (X d × X d) :=
  ({a d i} ×ˢ {b d i}) ∪ ({b d i} ×ˢ {a d i})

theorem cell_iff (i : Fin (d/2)) (z : X d × X d) :
    z ∈ cell d i ↔ z = (a d i, b d i) ∨ z = (b d i, a d i) := by
  rcases z with ⟨x,y⟩
  simp only [cell, Set.mem_union, Set.mem_prod, Set.mem_singleton_iff, Prod.mk.injEq]

theorem cell_measurable (i : Fin (d/2)) : MeasurableSet (cell d i) :=
  Set.Countable.measurableSet (Set.to_countable _)

theorem cell_subset (i : Fin (d/2)) : cell d i ⊆ crossings (X d) := by
  intro z hz
  exact (cases_cross d z).mpr ⟨i, (cell_iff d i z).mp hz⟩

theorem cell_unique {i j : Fin (d/2)} {z : X d × X d}
    (hi : z ∈ cell d i) (hj : z ∈ cell d j) : i = j := by
  rw [cell_iff] at hi hj
  rcases hi with rfl | rfl
  · rcases hj with h | h
    · exact a_injective d (Prod.mk.inj h).1
    exact (ab d i j (Prod.mk.inj h).1).elim
  rcases hj with h | h
  · exact (ab d i j (Prod.mk.inj h).2).elim
  exact b_injective d (Prod.mk.inj h).1

theorem cells : crossings (X d) = ⋃ i, cell d i := by
  ext z
  simp only [Set.mem_iUnion, cell_iff, cases_cross]

def mass (μ : ProbabilityMeasure (X d)) (x : X d) : ℝ := (μ : Measure (X d)).real {x}

variable (μ : ProbabilityMeasure (X d))

theorem cell_mass (i : Fin (d/2)) :
    ((μ : Measure (X d)).prod (μ : Measure (X d))).real (cell d i) =
      2 * mass d μ (a d i) * mass d μ (b d i) := by
  have h : Disjoint ({a d i} ×ˢ {b d i} : Set (X d × X d)) ({b d i} ×ˢ {a d i}) := by
    apply Set.disjoint_left.mpr
    intro z hl hr
    exact ab d i i ((show z.1 = a d i from hl.1).symm.trans (show z.1 = b d i from hr.1))
  rw [cell, measureReal_union h ((measurableSet_singleton _).prod (measurableSet_singleton _)),
    measureReal_prod_prod, measureReal_prod_prod]
  unfold mass
  ring

theorem crossing_eq :
    ((μ : Measure (X d)).prod (μ : Measure (X d))).real (crossings (X d)) =
      ∑ i, 2 * mass d μ (a d i) * mass d μ (b d i) := by
  have h (i j : Fin (d/2)) (hne : i ≠ j) : Disjoint (cell d i) (cell d j) :=
    Set.disjoint_left.mpr fun _ hi hj => hne (cell_unique d hi hj)
  rw [cells, measureReal_iUnion_fintype (fun i j => h i j) (cell_measurable d)]
  exact sum_congr rfl fun i _ => cell_mass d μ i

theorem hits {i : Fin (d/2)} {x : X d} (hx : x = a d i ∨ x = b d i) (j : Fin (d/2)) :
    bit {x} (a d j) + bit {x} (b d j) = if i = j then 1 else 0 := by
  by_cases he : i = j
  · subst j
    rcases hx with rfl | rfl <;> simp [bit, ab d i i, (ab d i i).symm]
  have ha : a d j ≠ a d i := fun h => he (a_injective d h.symm)
  have hb : b d j ≠ b d i := fun h => he (b_injective d h.symm)
  rcases hx with rfl | rfl
  · simp [bit, he, ha, (ab d i j).symm]
  simp [bit, he, hb, ab d j i]

theorem outputs {i : Fin (d/2)} {x : X d} (hx : x = a d i ∨ x = b d i) (j : Fin (d/2)) :
    bit {x} (a d j ⊓ b d j) + bit {x} (a d j ⊔ b d j) = 0 := by
  have hdiag : x.val.1 ≠ x.val.2 := by
    rcases hx with rfl | rfl <;> simp [a, b]
  have hm : a d j ⊓ b d j ≠ x := by
    intro h
    apply hdiag
    rw [← h]
    change min j.val (j.val+1) = min (j.val+1) j.val
    exact min_comm _ _
  have hj : a d j ⊔ b d j ≠ x := by
    intro h
    apply hdiag
    rw [← h]
    change max j.val (j.val+1) = max (j.val+1) j.val
    exact max_comm _ _
  simp [bit, hm, hj]

theorem middle_change {i : Fin (d/2)} {x : X d} (hx : x = a d i ∨ x = b d i)
    (z : X d × X d) : change (bit {x}) z = -bit (cell d i) z := by
  by_cases h : z ∈ crossings (X d)
  · obtain ⟨j, hj⟩ := (cases_cross d z).mp h
    have hz := (cell_iff d j z).mpr hj
    have hb : bit (cell d i) z = if i = j then 1 else 0 := by
      by_cases he : i = j
      · subst i
        rw [bit, Set.indicator_of_mem hz, if_pos rfl]
      have ho : z ∉ cell d i := fun hi => he (cell_unique d hi hz)
      rw [bit, Set.indicator_of_notMem ho, if_neg he]
    rw [hb]
    rcases hj with rfl | rfl
    · simp only [change, outputs d hx j, hits d hx j, zero_sub]
    simp only [change, inf_comm (b d j) (a d j), sup_comm (b d j) (a d j),
      add_comm (bit {x} (b d j)) (bit {x} (a d j)), outputs d hx j, hits d hx j, zero_sub]
  have ho : z ∉ cell d i := fun hi => h (cell_subset d i hi)
  rw [show bit (cell d i) z = 0 from Set.indicator_of_notMem ho _, neg_zero]
  have hc : z.1 ≤ z.2 ∨ z.2 ≤ z.1 := not_not.mp h
  rcases hc with hl | hr
  · simp [change, inf_eq_left.mpr hl, sup_eq_right.mpr hl]
  simp [change, inf_eq_right.mpr hr, sup_eq_left.mpr hr, add_comm]

theorem middle_step {i : Fin (d/2)} {x : X d} (hx : x = a d i ∨ x = b d i) :
    mass d ((op d).uncross μ) x = mass d μ x - mass d μ (a d i) * mass d μ (b d i) := by
  have hs := measurableSet_singleton x
  have ht : Test (bit {x}) := fun _ _ => (integrable_const _).indicator hs
  have hh := ((op d).change_formula μ ht).2
  simp_rw [middle_change d hx, integral_neg] at hh
  rw [bit_mass (cell_measurable d i), bit_mass hs, bit_mass hs, cell_mass] at hh
  change -(2 * mass d μ (a d i) * mass d μ (b d i)) =
    2 * (mass d ((op d).uncross μ) x - mass d μ x) at hh
  linarith only [hh]

end LinearRate.Strip
