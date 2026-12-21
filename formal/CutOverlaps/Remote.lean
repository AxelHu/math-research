import CutOverlaps.Budget

/-! The remote scales in the dyadic target schedule. Four steps
of the schedule clear the previous seventh power even with the
factor eight at the lower endpoint. -/

noncomputable section
namespace CutOverlaps

def width (c n i : ℕ) := c*n*2^i

def lowGrid (c n i : ℕ) := (2 : ℕ)^(width c n i) / 8

def highGrid (c n i : ℕ) := ((2 : ℕ)^(width c n i))^7

def dropAt (e : ℕ → ℝ) (c n i : ℕ) :=
  e (lowGrid c n i) - e (highGrid c n i)

theorem ordered_grids (c n i : ℕ) : lowGrid c n i ≤ highGrid c n i := by
  unfold lowGrid highGrid
  exact (Nat.div_le_self _ _).trans (le_self_pow₀ (one_le_pow₀ (by decide : 1 ≤ (2:ℕ))) (by decide))

theorem advance {c n : ℕ} (hc : 0 < c) (hn : 0 < n) (i : ℕ) :
    highGrid c n i ≤ lowGrid c n (i+4) := by
  have z : 0 < width c n i := by unfold width; positivity
  have a : width c n (i+4) = width c n i * 16 := by
    unfold width
    rw [pow_add,←mul_assoc]
    norm_num
  rw [highGrid,lowGrid,a,←pow_mul]
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 8)).mpr
  rw [show (8:ℕ) = 2^3 by norm_num,←pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem monotone_low (c n : ℕ) : Monotone (lowGrid c n) := by
  intro i j h
  unfold lowGrid width
  exact Nat.div_le_div_right (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)))

theorem four_sum (u : ℕ → ℝ) (hn : ∀ i, 0 ≤ u i) (ha : Antitone u) (t : Finset ℕ) :
    ∑ i ∈ t, (u i - u (i+4)) ≤ 4*u 0 := by
  let m := t.sup id + 1
  have sub : t ⊆ Finset.range m :=
    fun _ hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))
  have front : ∑ i ∈ Finset.range 4, u i ≤ 4 * u 0 := by
    calc
      _ ≤ ∑ _ ∈ Finset.range 4, u 0 := Finset.sum_le_sum fun i _ => ha (Nat.zero_le i)
      _ = _ := by simp
  have tail : 0 ≤ ∑ i ∈ Finset.range 4, u (m+i) := Finset.sum_nonneg fun i _ => hn _
  have e : (∑ i ∈ Finset.range m, u i) + (∑ i ∈ Finset.range 4, u (m+i)) =
      (∑ i ∈ Finset.range 4, u i) + (∑ i ∈ Finset.range m, u (i+4)) := by
    conv_rhs => arg 2; arg 2; ext i; rw [add_comm i 4]
    rw [←Finset.sum_range_add,←Finset.sum_range_add,add_comm m 4]
  calc
    _ ≤ ∑ i ∈ Finset.range m, (u i - u (i+4)) :=
      Finset.sum_le_sum_of_subset_of_nonneg sub
        (fun i _ _ => sub_nonneg.mpr (ha (Nat.le_add_right i _)))
    _ ≤ _ := by rw [Finset.sum_sub_distrib]; linarith only [front,tail,e]

theorem total_drop {c n : ℕ} (hc : 0 < c) (hn : 0 < n) {e : ℕ → ℝ}
    (he : Antitone e) (z : ∀ j, 0 ≤ e j) (t : Finset ℕ) :
    ∑ i ∈ t, dropAt e c n i ≤ 4 * e ((2:ℕ)^(c*n) / 8) := by
  let u := fun i => e (lowGrid c n i)
  have a : Antitone u := he.comp_monotone (monotone_low c n)
  have d : u 0 = e ((2:ℕ)^(c*n) / 8) := by simp [u,lowGrid,width]
  rw [←d]
  exact (Finset.sum_le_sum (s := t) fun i _ =>
    sub_le_sub_left (he (advance hc hn i)) (u i)).trans
      (four_sum u (fun i => z _) a t)

end CutOverlaps
