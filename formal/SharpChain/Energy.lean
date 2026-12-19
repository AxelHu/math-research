import SharpChain.Bands

/-! Charging same-level atoms and both neighboring levels to the same chain.
The two directed replacement terms are summed only once each. -/

noncomputable section
namespace SharpChain

open scoped Classical

universe u
variable {α : Type u} {w : α → ℝ}

private theorem peak_nonneg {S : Finset α} (hw : ∀ x ∈ S, 0 ≤ w x) :
    0 ≤ peak w S := by
  by_cases hs : S.Nonempty
  · rw [peak, dif_pos hs]
    exact hw _ (S.exists_max_image w hs).choose_spec.1
  · rw [peak, dif_neg hs]

private theorem short_front (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (n : ℕ) :
    ∑ i ∈ Finset.range (n-1), f i ≤ ∑ i ∈ Finset.range n, f i :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.sub_le n 1))
    (fun i _ _ => hf i)

private theorem short_back (f : ℕ → ℝ) (hf : ∀ i, 0 ≤ f i) (n : ℕ) :
    ∑ i ∈ Finset.range (n-1), f (i+1) ≤ ∑ i ∈ Finset.range n, f i := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ']
    exact le_add_of_nonneg_right (hf 0)

variable [PartialOrder α] {K V : Finset α} {r : α → ℕ} {d : ℕ}
variable (W : ∀ x ∈ V, Window K x)

theorem upMass_nonneg (r : α → ℕ) (hw : ∀ x ∈ V, 0 ≤ w x) (i : ℕ) :
    0 ≤ upMass V r w W i := by
  refine Finset.sum_nonneg fun x hx => ?_
  have hv := (mem_level.mp hx).1
  rw [upTerm_on hv]
  exact mul_nonneg (hw x hv) (peak_nonneg fun y hy => hw y (Finset.mem_filter.mp hy).1)

theorem downMass_nonneg (r : α → ℕ) (hw : ∀ x ∈ V, 0 ≤ w x) (i : ℕ) :
    0 ≤ downMass V r w W i := by
  refine Finset.sum_nonneg fun x hx => ?_
  have hv := (mem_level.mp hx).1
  rw [downTerm_on hv]
  exact mul_nonneg (hw x hv) (peak_nonneg fun y hy => hw y (Finset.mem_filter.mp hy).1)

/-- Weight the simultaneous insertion inequality by the point mass and sum. -/
theorem point_charges (hK : Heaviest K V w) (hw : ∀ x ∈ V, 0 ≤ w x) (r : α → ℕ) :
    (∑ x ∈ V, w x ^ 2) + ((∑ x ∈ V, upTerm V r w W x) +
      ∑ x ∈ V, downTerm V r w W x) ≤ crossMass V K w := by
  rw [crossMass_conflict, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [upTerm_on hx, downTerm_on hx]
  calc
    _ = w x * (w x + (W x hx).down r V w + (W x hx).up r V w) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left ((W x hx).replacement hK hx r) (hw x hx)

/-- The chain interaction pays for the full diagonal and one upper and one
lower correction for each consecutive pair of ranks. -/
theorem chain_charges (hK : Heaviest K V w) (hf : ∀ x ∈ V, 1 ≤ r x ∧ r x < d)
    (hw : ∀ x ∈ V, 0 ≤ w x) :
    (∑ i ∈ Finset.range (d-1), levelSquare V r w (i+1)) +
      ∑ i ∈ Finset.range (d-2), (upMass V r w W (i+1) + downMass V r w W (i+2)) ≤
        crossMass V K w := by
  rw [Finset.sum_add_distrib]
  refine le_trans ?_ (point_charges W hK hw r)
  have hs : (∑ i ∈ Finset.range (d-1), levelSquare V r w (i+1)) = ∑ x ∈ V, w x ^ 2 :=
    sum_levels hf _
  rw [hs]
  refine add_le_add le_rfl (add_le_add ?_ ?_)
  · rw [← sum_levels hf (upTerm V r w W)]
    exact short_front (fun i => upMass V r w W (i+1))
      (fun i => upMass_nonneg W r hw (i+1)) (d-1)
  · rw [← sum_levels hf (downTerm V r w W)]
    exact short_back (fun i => downMass V r w W (i+1))
      (fun i => downMass_nonneg W r hw (i+1)) (d-1)

/-- The finite weighted lower bound, before any threshold integration. -/
theorem level_energy (hr : RectRank r) (hK : Heaviest K V w)
    (hf : ∀ x ∈ V, 1 ≤ r x ∧ r x < d) (hw : ∀ x ∈ V, 0 ≤ w x) :
    (∑ i ∈ Finset.range (d-1), (levelMass V r w (i+1) ^ 2 + levelSquare V r w (i+1))) +
      2 * ∑ i ∈ Finset.range (d-2),
        (adjacent V r w (i+1) + upMass V r w W (i+1) + downMass V r w W (i+2)) ≤
      crossMass (K ∪ V) (K ∪ V) w := by
  rw [hK.split_mass]
  refine le_trans ?_ (add_le_add (outside_bands hr hf hw)
    (mul_le_mul_of_nonneg_left (chain_charges W hK hf hw) (by norm_num : (0 : ℝ) ≤ 2)))
  apply le_of_eq
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

end SharpChain
