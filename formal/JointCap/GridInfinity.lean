import JointCap.GridReverse

/-! The endpoint at infinity, expressed by bounds on every row and an
attaining row. No limits in q or choice of a common maximizing cell are needed. -/

noncomputable section

open Real
open scoped Classical

namespace JointCap

variable {V Y B : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {a : Family V} {Q : V →L[ℝ] Y} {R n J v T : ℝ}
  {k : a.I → B} {c : a.I → ℝ}

theorem grid_peak_exists (k : a.I → B) (htotal : ∑ i, a.p i = 1) :
    ∃ j, ∀ i, gridMass a k (k i) ≤ gridMass a k (k j) := by
  have hn := Finset.nonempty_of_sum_ne_zero (htotal.trans_ne one_ne_zero)
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ
    (fun i => gridMass a k (k i)) hn
  exact ⟨j, fun i => hj i (Finset.mem_univ i)⟩

theorem grid_peak_upper (hp : ∀ i, 0 < a.p i) (hJ : 0 < J)
    (htime : ∀ i, a.duration i ≤ T) (hv : 0 ≤ v) {j : a.I}
    (hj : ∀ i, gridMass a k (k i) ≤ gridMass a k (k j)) (i : a.I) :
    v * a.duration i + log (a.p i / gridCharge a k J i) ≤
      v * T + log J + log (gridMass a k (k j)) := by
  rw [grid_log_ratio k hp hJ, ← add_assoc]
  exact add_le_add (add_le_add_left (mul_le_mul_of_nonneg_left (htime i) hv) _)
    (log_le_log (gridMass_pos k hp i) (hj i))

theorem grid_peak_zero (hp : ∀ i, 0 < a.p i) (hJ : 0 < J) {j : a.I}
    (hj : ∀ i, gridMass a k (k i) ≤ gridMass a k (k j)) :
    IsGreatest (Set.range fun i => log (a.p i / gridCharge a k J i))
      (log J + log (gridMass a k (k j))) := by
  refine ⟨⟨j, grid_log_ratio k hp hJ j⟩, ?_⟩
  rintro _ ⟨i, rfl⟩
  apply (grid_log_ratio k hp hJ i).trans_le
  exact add_le_add_right (log_le_log (gridMass_pos k hp i) (hj i)) _

/-- Every occupied cell has a row whose probability-to-charge ratio
dominates the mass of that cell. -/
theorem grid_peak_row (hp : ∀ i, 0 < a.p i) (hc : Admissible a Q R n c)
    (hcell : GridClique a Q R n k) (j : a.I) :
    ∃ i, k i = k j ∧ gridMass a k (k j) ≤ a.p i / c i := by
  by_contra! h
  have hlt : gridMass a k (k j) <
      ∑ i with k i = k j, gridMass a k (k j) * c i := by
    apply Finset.sum_lt_sum
    · exact fun i hi => ((div_lt_iff₀ (hc.pos i)).mp (h i (Finset.mem_filter.mp hi).2)).le
    · exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩,
        (div_lt_iff₀ (hc.pos j)).mp (h j rfl)⟩
  rw [← Finset.mul_sum] at hlt
  exact hlt.not_ge (mul_le_of_le_one_right (gridMass_pos k hp j).le
    (grid_cell_cap hc hcell (k j)))

theorem grid_peak_lower (hp : ∀ i, 0 < a.p i) (hc : Admissible a Q R n c)
    (hcell : GridClique a Q R n k) (htime : ∀ i, n ≤ a.duration i)
    (hv : 0 ≤ v) (j : a.I) :
    ∃ i, v * n + log (gridMass a k (k j)) ≤ v * a.duration i + log (a.p i / c i) := by
  obtain ⟨i, _, hi⟩ := grid_peak_row hp hc hcell j
  exact ⟨i, add_le_add (mul_le_mul_of_nonneg_left (htime i) hv)
    (log_le_log (gridMass_pos k hp j) hi)⟩

theorem grid_peak_certificate (hp : ∀ i, 0 < a.p i) (hJ : 0 < J)
    (hbound : GridBound a Q R n k J) (htime : ∀ i, a.duration i ≤ T)
    (hv : 0 ≤ v) {j : a.I} (hj : ∀ i, gridMass a k (k i) ≤ gridMass a k (k j))
    (hH : v * T + log J < -log (gridMass a k (k j))) :
    Admissible a Q R n (gridCharge a k J) ∧
      ∀ i, v * a.duration i + log (a.p i / gridCharge a k J i) < 0 := by
  refine ⟨grid_admissible hp hJ hbound, fun i => ?_⟩
  exact lt_of_le_of_lt (grid_peak_upper hp hJ htime hv hj i) (by linarith only [hH])

end JointCap
