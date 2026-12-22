import CutOverlaps.BookDraws

/-! Discrete uniform smoothing. A translated average changes only
by its two endpoints at the next lattice site. -/

noncomputable section
open MeasureTheory
namespace CutOverlaps.Step

def average (d : ℕ) (f : ℤ → ℝ) (z : ℤ) :=
  (∑ i ∈ Finset.range d, f (z + i)) / d

variable {d : ℕ} {f : ℤ → ℝ}

theorem average_mem (hd : 0 < d) (hf : ∀ z, f z ∈ Set.Icc 0 1) (z : ℤ) :
    average d f z ∈ Set.Icc 0 1 := by
  have p : 0 < (d : ℝ) := by positivity
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ => (hf _).1) p.le,
    (div_le_iff₀ p).mpr ?_⟩
  simpa using Finset.sum_le_card_nsmul (Finset.range d)
    (fun i : ℕ => f (z+i)) 1 (fun _ _ => (hf _).2)

theorem increment_one (hd : 0 < d) (hf : ∀ z, f z ∈ Set.Icc 0 1) (z : ℤ) :
    |average d f (z+1) - average d f z| * d ≤ 1 := by
  have p : 0 < (d : ℝ) := by positivity
  have h := (Finset.sum_range_succ' (fun i : ℕ => f (z+i)) d).symm.trans
    (Finset.sum_range_succ (fun i : ℕ => f (z+i)) d)
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero,
    show ∀ i : ℤ, z + (i + 1) = z + 1 + i by intro; ring] at h
  unfold average
  rw [← sub_div, abs_div, abs_of_pos p, div_mul_cancel₀ _ p.ne']
  exact abs_le.mpr ⟨by linarith [(hf z).2,(hf (z+d)).1],
    by linarith [(hf z).1,(hf (z+d)).2]⟩

theorem increment_nat (hd : 0 < d) (hf : ∀ z, f z ∈ Set.Icc 0 1) (z : ℤ) (n : ℕ) :
    |average d f (z+n) - average d f z| * d ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, Nat.cast_succ, ← add_assoc]
    have tri := abs_sub_le (average d f (z+n+1)) (average d f (z+n)) (average d f z)
    have tri' := mul_le_mul_of_nonneg_right tri (Nat.cast_nonneg (α := ℝ) d)
    rw [add_mul] at tri'
    linarith only [increment_one hd hf (z+n),ih,tri']

theorem average_dist (hd : 0 < d) (hf : ∀ z, f z ∈ Set.Icc 0 1) (x y : ℤ) :
    |average d f x - average d f y| * d ≤ |(x:ℝ) - y| := by
  wlog h : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm (x:ℝ)]
    exact this y x (le_of_not_ge h)
  have eq : ((x - y).toNat:ℤ) = x-y := Int.toNat_of_nonneg (sub_nonneg.mpr h)
  have test := increment_nat hd hf y (x-y).toNat
  rw [eq,add_sub_cancel] at test
  have e : ((x-y).toNat:ℝ) = x - (y:ℝ) := by exact_mod_cast eq
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr h)), ← e]
  exact test

theorem average_double (d : ℕ) (f : ℤ → ℝ) (z : ℤ) :
    average (d + d) f z = (average d f z + average d f (z+d)) / 2 := by
  unfold average
  rw [Finset.sum_range_add, Nat.cast_add]
  simp only [Nat.cast_add, add_assoc]
  rw [← sub_eq_zero]
  ring_nf

end CutOverlaps.Step
