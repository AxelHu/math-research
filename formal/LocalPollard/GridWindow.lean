import LocalPollard.GridBase

/-! Bounds for translated windows after thinning on a fixed mesh. -/

open MeasureTheory Set
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard

variable {P T : ℝ → ℝ} {h cap u : ℝ} {n : ℕ}

/-- Integrate over a consecutive string of cells, starting at mesh index `k`. -/
theorem grid_string (hp : Profile P) (h : ℝ) (k l : ℕ) :
    block P (k*h) (l*h) =
      ∑ j ∈ Finset.range l, block P (((k+j : ℕ) : ℝ)*h) h := by
  have hs := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun j : ℕ => ((k+j : ℕ) : ℝ)*h) (n := l) (f := P) (μ := volume)
    (fun _ _ => hp.ii _ _)
  simpa only [block, Nat.cast_add, Nat.cast_zero, Nat.cast_one, add_mul, zero_mul,
    one_mul, add_zero, add_assoc] using hs.symm

private theorem max_zero_start {F : ℝ → ℝ} (hf : Profile F)
    (hz : ∀ x ≤ 0, F x = 0) (u l : ℝ) :
    block F u l ≤ block F (max u 0) l := by
  rcases le_total 0 u with hu | hu
  · rw [max_eq_left hu]
  rw [max_eq_right hu]
  have hzero : (∫ x in u..(0 : ℝ), F x) = 0 := by
    calc
      _ = ∫ _x in u..(0 : ℝ), (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hu]
        exact fun {x} hx => hz x hx.2
      _ = 0 := by simp
  have hadd := intervalIntegral.integral_add_adjacent_intervals (hf.ii u 0) (hf.ii 0 (u+l))
  have hadd' := intervalIntegral.integral_add_adjacent_intervals
    (hf.ii 0 (u+l)) (hf.ii (u+l) l)
  have hn : 0 ≤ ∫ x in (u+l)..l, F x :=
    intervalIntegral.integral_nonneg (add_le_of_nonpos_left hu) (fun x _ => hf.nn x)
  unfold block
  rw [zero_add, ← hadd, hzero, zero_add, ← hadd']
  exact le_add_of_nonneg_right hn

/-- A window of length `m*h` meets at most `m+1` cells in positive length. -/
theorem gridClip_window (hp : Profile P) (hh : 0 < h) (hc : 0 ≤ cap)
    (n m : ℕ) (u : ℝ) :
    block (gridClip P n h cap) u (m*h) ≤ ((m : ℝ)+1)*cap*h := by
  have hf := gridClip_profile hp hh hc n
  refine (max_zero_start hf (fun _ hx => gridClip_nonpos P hh cap n hx) u _).trans ?_
  let v := max u 0
  let k := ⌊v/h⌋₊
  have hkv : (k : ℝ)*h ≤ v :=
    (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg (le_max_right _ _) hh.le))
  have hvk : v < ((k : ℝ)+1)*h := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)
  have hupp : v+(m : ℝ)*h ≤ (k : ℝ)*h+((↑(m+1 : ℕ) : ℝ)*h) := by
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [hvk]
  have hs : block (gridClip P n h cap) v (m*h) ≤
      block (gridClip P n h cap) (k*h) ((m+1 : ℕ)*h) :=
    intervalIntegral.integral_mono_interval hkv (le_add_of_nonneg_right (by positivity))
      hupp (ae_of_all _ hf.nn) (hf.ii _ _)
  refine hs.trans ?_
  rw [grid_string hf]
  refine (Finset.sum_le_sum (s := Finset.range (m+1))
    (fun j _ => gridClip_block_le hp hh hc n (k+j))).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one, mul_assoc]

theorem gridClip_h (hp : Profile P) (hh : 0 < h) (hc : 0 ≤ cap) (n : ℕ) (u : ℝ) :
    block (gridClip P n h cap) u h ≤ 2*cap*h := by
  simpa only [Nat.cast_one, one_mul, one_add_one_eq_two] using
    gridClip_window hp hh hc n 1 u

theorem gridClip_two_h (hp : Profile P) (hh : 0 < h) (hc : 0 ≤ cap) (n : ℕ) (u : ℝ) :
    block (gridClip P n h cap) u (2*h) ≤ 3*cap*h := by
  have he := gridClip_window hp hh hc n 2 u
  norm_num at he
  exact he

/-- Every mesh cell of a tested profile attains the cap after thinning. -/
theorem gridClip_tested_block (hT : Profile T) (hh : 0 < h) (hc : 0 ≤ cap)
    (he : (n : ℝ)*h = 1) (ht : Tested T h cap) {i : ℕ} (hi : i < 2*n) :
    block (gridClip T (2*n) h cap) (i*h) h = cap*h := by
  rw [gridClip_block hT hh hc hi]
  apply min_eq_right
  have hl : (i : ℝ)+1 ≤ ((2*n : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hi
  have hb := mul_le_mul_of_nonneg_right hl hh.le
  rw [Nat.cast_mul, Nat.cast_ofNat, mul_assoc, he, mul_one, add_mul, one_mul] at hb
  exact ht _ (by positivity) hb

/-- Each unit interval starting in `[0,1]` contains at least `n-1` full cells. -/
theorem gridClip_unit (hT : Profile T) (hh : 0 < h) (hc : 0 ≤ cap)
    (he : (n : ℝ)*h = 1) (ht : Tested T h cap) (hu : 0 ≤ u) (hv : u ≤ 1) :
    cap*(1-h) ≤ block (gridClip T (2*n) h cap) u 1 := by
  let k := ⌈u/h⌉₊
  have hpos : 0 < n := by
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, Nat.cast_zero, zero_mul] at he
    exact zero_ne_one he
  have hkn : k ≤ n := Nat.ceil_le.mpr ((div_le_iff₀ hh).mpr (hv.trans_eq he.symm))
  have huk : u ≤ (k : ℝ)*h := (div_le_iff₀ hh).mp (Nat.le_ceil _)
  have hku : (k : ℝ)*h < u+h := by
    have hb := mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hu hh.le)) hh
    rw [add_mul, div_mul_cancel₀ _ hh.ne', one_mul] at hb
    exact hb
  have hlen : ((n-1 : ℕ) : ℝ)*h = 1-h := by
    rw [Nat.cast_pred hpos, sub_mul, one_mul, he]
  have hf := gridClip_profile hT hh hc (2*n)
  calc
    _ = block (gridClip T (2*n) h cap) (k*h) ((n-1 : ℕ)*h) := by
      rw [grid_string hf]
      have hg (j : ℕ) (hj : j ∈ Finset.range (n-1)) :
          block (gridClip T (2*n) h cap) (((k+j : ℕ) : ℝ)*h) h = cap*h := by
        apply gridClip_tested_block hT hh hc he ht
        have := Finset.mem_range.mp hj
        omega
      rw [Finset.sum_congr rfl hg, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        mul_left_comm, hlen]
    _ ≤ _ := intervalIntegral.integral_mono_interval huk
      (le_add_of_nonneg_right (by positivity)) (by linarith only [hku, hlen])
      (ae_of_all _ hf.nn) (hf.ii _ _)

end LocalPollard
