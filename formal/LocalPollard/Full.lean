import LocalPollard.Complement

open MeasureTheory Set Topology
open Filter hiding join
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard

variable {P Q T : ℝ → ℝ} {h α d : ℝ} {n : ℕ}

/-- Cells on which the complement of the second factor has small mass. -/
def full (Q : ℝ → ℝ) (n : ℕ) (h α : ℝ) : Finset ℕ :=
  (Finset.range n).filter fun i => h - block Q (i*h) h < α*h/2

theorem cost_full (hp : Band P) (hq : Band Q) (hr : Profile T)
    (hh : 0 < h) (he : (n : ℝ)*h = 1) (ht : Tested T h α) :
    mass P * (↑(full Q n h α).card * (α*h/2)) ≤ triple P Q T := by
  refine cost_ge hp hq hr _ fun x hx => ?_
  have hf := fibre_band hq hr x
  rw [← block_sum hf.int hf.out he]
  calc
    _ = ∑ _i ∈ full Q n h α, α*h/2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ full Q n h α, block (fibre Q T x) (i*h) h := by
      refine Finset.sum_le_sum ?_
      intro i hi
      obtain ⟨hi',hi''⟩ := Finset.mem_filter.mp hi
      obtain ⟨hu,hv⟩ := grid_pos hh he (Finset.mem_range.mp hi')
      linarith only [fibre_cell hq hr hh ht hu hv hx, hi'']
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => intervalIntegral.integral_nonneg (by linarith : (i : ℝ)*h ≤ i*h+h)
        fun y _ => hf.nn y)

theorem mask_opposite (hp : Band P) (hq : Band Q) (hr : Profile T)
    (hh : 0 < h) (ha : 0 ≤ α) (k : ℕ) (s : Finset ℕ) :
    triple (gridMask P s h) (opposite Q) (gridClip T k h α) ≤
      (1 - mass Q) * ((s.card : ℝ)*(2*α*h)) := by
  have hu := gridMask_band hp hh s
  have hv := opposite_band hq
  have hw := gridClip_profile hr hh ha k
  rw [triple_swap hu.int hv.int hw, ← opposite_mass hq, mass, ← integral_mul_const]
  refine integral_mono (weighted_band hv hu hw).int (hv.int.mul_const _) ?_
  intro x
  change weighted _ _ _ x ≤ opposite Q x * _
  rw [weighted_eq]
  apply mul_le_mul_of_nonneg_left _ (hv.nn x)
  unfold fibre
  simp_rw [add_comm x]
  exact gridMask_shift_le hp.toProfile hr hh ha k s x

/-- A small union of almost full cells cannot hold too much of the
first mass. The thinned test has exactly the required mass in each
grid cell, but need not satisfy the original sliding-window test. -/
theorem masked_cost (hp : Band P) (hq : Band Q) (hr : Profile T)
    (hh : 0 < h) (ha : 0 ≤ α) (he : (n : ℝ)*h = 1) (ht : Tested T h α)
    (s : Finset ℕ) :
    α*(1-h)*mass (gridMask P s h) ≤
      triple P Q T + (1 - mass Q) * ((s.card : ℝ)*(2*α*h)) := by
  have hu := gridMask_band hp hh s
  have hw := gridClip_profile hr hh ha (2*n)
  refine (split_cost hu hq hw fun _ hx => gridClip_unit hr hh ha he ht hx.1 hx.2).trans ?_
  apply add_le_add _ (mask_opposite hp hq hr hh ha (2*n) s)
  have ha' := triple_int hu.int hq.int hw
  have hb := triple_int hp.int hq.int hr
  have hc := integral_mono ha' hb (by
    intro z
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (gridMask_le hp.toProfile hh s z.1) (hq.nn _))
      (gridClip_le hr hh ha (2*n) _) (hw.nn _) (mul_nonneg (hp.nn _) (hq.nn _)))
  rw [integral_prod _ ha',integral_prod _ hb] at hc
  exact hc

theorem mask_cross_loss (hp : Band P) (hq : Band Q) (hh : 0 < h)
    (he : (n : ℝ)*h = 1) (α : ℝ) :
    (mass P - mass (gridMask P (full Q n h α) h))*(α*h/2) ≤
      ∫ t in -h..h, cross P (opposite Q) t := by
  apply le_trans _ (grid_cross_le hp (opposite_band hq) hh he)
  rw [gridMask_mass hp.toProfile hh (full Q n h α), ← block_sum hp.int hp.out he,
    full, Finset.sum_filter, ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine Finset.sum_le_sum ?_
  intro i hi
  obtain ⟨hu,hv⟩ := grid_pos hh he (Finset.mem_range.mp hi)
  have hpos : 0 ≤ block P (i*h) h :=
    intervalIntegral.integral_nonneg (by linarith : (i : ℝ)*h ≤ i*h+h) fun x _ => hp.nn x
  split
  · rw [sub_self, zero_mul]
    exact mul_nonneg hpos (intervalIntegral.integral_nonneg
      (by linarith : (i : ℝ)*h ≤ i*h+h) fun x _ => (opposite_band hq).nn x)
  · rename_i hno
    rw [sub_zero, opposite_block hq hh hu hv]
    exact mul_le_mul_of_nonneg_left (le_of_not_gt hno) hpos

end LocalPollard
