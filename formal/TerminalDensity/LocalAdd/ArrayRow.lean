import TerminalDensity.LocalAdd.ArrayMesh

/-! A single row of the triangle. Reflection is applied to the error cells,
not to the incoming grid. Thus a legal error is charged only once. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.LocalAdd.ArrayTransfer

variable {N p i u : ℕ} {α : ℕ → ℝ} {R : ℕ → ℕ} {E : ℕ → ℝ} {ε x y : ℝ}

def jump (α : ℕ → ℝ) (k : ℕ) : ℝ := |α (k+1) - α k|

def variation (N : ℕ) (α : ℕ → ℝ) (x : ℝ) : ℝ :=
  charge N (Finset.range N) id (jump α) x +
    charge N (Finset.range N) Nat.succ (jump α) x

def fee (p : ℕ) (α : ℕ → ℝ) (R : ℕ → ℕ) (E : ℕ → ℝ) (u k : ℕ) : ℝ :=
  E u * max (α k + (R (2*u-k) : ℝ) - (p : ℝ)) 0

def reflected (N p : ℕ) (α : ℕ → ℝ) (R : ℕ → ℕ) (E : ℕ → ℝ) (u : ℕ) : ℝ → ℝ :=
  charge N (Finset.Ico 1 u) (fun k => 2*u-k) (fee p α R E u)

def majorant (N p : ℕ) (α : ℕ → ℝ) (R : ℕ → ℕ) (E : ℕ → ℝ)
    (ε : ℝ) (u : ℕ) (y x : ℝ) : ℝ :=
  charge N (edges u) id (fun _ => ε) x +
    (reflected N p α R E u (2*y-x) + variation N α x)

theorem variation_nn (N : ℕ) (α : ℕ → ℝ) (x : ℝ) : 0 ≤ variation N α x :=
  add_nonneg (charge_nn _ _ _ (fun _ => abs_nonneg _) _)
    (charge_nn _ _ _ (fun _ => abs_nonneg _) _)

theorem fee_nn (hE : ∀ u, E u ∈ Icc (0 : ℝ) 1) (p : ℕ) (α : ℕ → ℝ)
    (R : ℕ → ℕ) (u k : ℕ) : 0 ≤ fee p α R E u k :=
  mul_nonneg (hE u).1 (le_max_right _ _)

theorem majorant_nn (he : 0 < ε) (hE : ∀ u, E u ∈ Icc (0 : ℝ) 1)
    (N p : ℕ) (α : ℕ → ℝ) (R : ℕ → ℕ) (u : ℕ) (y x : ℝ) :
    0 ≤ majorant N p α R E ε u y x :=
  add_nonneg (charge_nn _ _ _ (fun _ => he.le) _)
    (add_nonneg (charge_nn _ _ _ (fee_nn hE p α R u) _) (variation_nn _ _ _))

private theorem near_jump (hn : 0 < N) (α : ℕ → ℝ) (hx : 0 ≤ x)
    {l k : ℕ} (hli : l = ⌊(N : ℝ)*x⌋₊) (hl : l < N)
    (hnear : k = l ∨ k = l+1 ∨ k+1 = l) : |α l - α k| ≤ variation N α x := by
  have nn (j : ℕ) : 0 ≤ jump α j := abs_nonneg _
  rcases hnear with rfl | rfl | hprev
  · rw [sub_self, abs_zero]
    exact variation_nn _ _ _
  · rw [abs_sub_comm]
    exact (single_charge hn nn (Finset.mem_range.mpr hl) hx (idx := id) hli).trans
      (le_add_of_nonneg_right (charge_nn _ _ _ nn _))
  · have hk : k < N := by omega
    rw [← hprev]
    exact (single_charge hn nn (Finset.mem_range.mpr hk) hx (idx := Nat.succ)
      (hprev.trans hli)).trans (le_add_of_nonneg_left (charge_nn _ _ _ nn _))

private theorem fee_covers (hE : ∀ u, E u ∈ Icc (0 : ℝ) 1)
    {l k j : ℕ} (hin : (i : ℝ) + ε < α l) (hout : ¬ i + R j < p)
    (hj : 2*u-k = j) :
    ε * E u ≤ fee p α R E u k + |α l - α k| := by
  have hr : (p : ℝ) ≤ (i : ℝ) + (R j : ℝ) := by exact_mod_cast le_of_not_gt hout
  have h : ε ≤ max (α k + (R j : ℝ) - (p : ℝ)) 0 + |α l - α k| := by
    linarith only [hin, hr, le_abs_self (α l - α k),
      le_max_left (α k + (R j : ℝ) - (p : ℝ)) 0]
  rw [mul_comm ε, fee, hj]
  apply (mul_le_mul_of_nonneg_left h (hE u).1).trans
  rw [mul_add]
  exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) (hE u).2)

/-- Pointwise bound on the half-open triangle, with no assumptions on the values
of the ranks or incoming scores outside the tested row. -/
theorem point_bound (hn : 0 < N) (he : 0 < ε) (hE : ∀ u, E u ∈ Icc (0 : ℝ) 1)
    (α : ℕ → ℝ) (R : ℕ → ℕ) (p i : ℕ) (hy : y ∈ Ico (0 : ℝ) 1)
    (hx : x ∈ Ico (0 : ℝ) y) :
    ε * (arrayIn N i ε α x * arrayActive N E y * (1 - arrayOut N p i R (2*y-x))) ≤
      majorant N p α R E ε ⌊(N : ℝ)*y⌋₊ y x := by
  let l := ⌊(N : ℝ)*x⌋₊
  let u := ⌊(N : ℝ)*y⌋₊
  let j := ⌊(N : ℝ)*(2*y-x)⌋₊
  have nn := majorant_nn he hE N p α R u y x
  change ε * ((if (i : ℝ) + ε < α l then 1 else 0) * E u *
    (1 - if i + R j < p then 1 else 0)) ≤ majorant N p α R E ε u y x
  by_cases hin : (i : ℝ) + ε < α l
  swap
  · simpa only [if_neg hin, zero_mul, mul_zero] using nn
  rw [if_pos hin, one_mul]
  by_cases hout : i + R j < p
  · simpa only [if_pos hout, sub_self, mul_zero] using nn
  rw [if_neg hout, sub_zero, mul_one]
  have hnn := charge_nn N (edges u) id (v := fun _ => ε) (fun _ => he.le) x
  have hf := fee_nn hE p α R u
  by_cases hb : l ∈ edges u
  · have h₁ := single_charge hn (v := fun _ => ε) (fun _ => he.le) hb hx.1 (idx := id) rfl
    exact (mul_le_of_le_one_right he.le (hE u).2).trans (h₁.trans
      (le_add_of_nonneg_right (add_nonneg (charge_nn _ _ _ hf _) (variation_nn _ _ _))))
  have hp := floor_pair (mul_nonneg (Nat.cast_nonneg N) hx.1)
    (mul_le_mul_of_nonneg_left hx.2.le (Nat.cast_nonneg N : (0 : ℝ) ≤ N))
  rw [show 2*((N : ℝ)*y)-(N : ℝ)*x = (N : ℝ)*(2*y-x) by ring] at hp
  obtain ⟨k, hk, heq, hnear⟩ := legal_test hp.1 hp.2.1 hp.2.2 hb
  have h₁ := single_charge hn hf hk (show 0 ≤ 2*y-x by linarith [hx.1, hx.2])
    (idx := fun v => 2*u-v) heq
  have h₂ := near_jump hn α hx.1 (l := l) rfl
    (index_lt hn ⟨hx.1, hx.2.trans hy.2⟩) hnear
  exact (fee_covers hE hin hout heq).trans ((add_le_add h₁ h₂).trans
    (le_add_of_nonneg_left hnn))

end TerminalDensity.LocalAdd.ArrayTransfer
