import PowerRecovery.Weights

/-! Unnormalised products for the equally spaced square grid, including zero. -/

noncomputable section
namespace PowerRecovery.Grid

open Finset

def fac (n : ℕ) : ℝ := ∏ i ∈ range n, ((i : ℝ)+1)

theorem fac_pos (n : ℕ) : 0 < fac n := prod_pos (fun _ _ => by positivity)

theorem fac_succ (n : ℕ) : fac (n+1) = fac n * (n+1 : ℝ) := prod_range_succ _ _

theorem fac_shift (m n : ℕ) :
    fac (m+n) = fac m * ∏ i ∈ range n, ((m : ℝ) + i + 1) := by
  simp only [fac, prod_range_add, Nat.cast_add]

theorem fac_down (j : ℕ) : ∏ i ∈ range j, ((j : ℝ)-i) = fac j := by
  rw [fac, ← prod_range_reflect (fun i : ℕ => (i : ℝ)+1)]
  refine prod_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [Nat.cast_sub (by omega : i ≤ j-1), Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one]
  ring

theorem fac_up {j : ℕ} (hj : 1 ≤ j) :
    2 * fac j * ∏ i ∈ range j, ((j : ℝ)+i) = fac (j+j) := by
  have h := fac_shift (j-1) j
  have ht : j - 1 + j + 1 = j+j := by omega
  have hk : j-1+1 = j := by omega
  have h0 : (∏ i ∈ range j, (((j-1 : ℕ) : ℝ)+i+1)) =
      ∏ i ∈ range j, ((j : ℝ)+i) := by
    refine prod_congr rfl fun i _ => ?_
    rw [Nat.cast_sub hj, Nat.cast_one]
    ring
  rw [h0] at h
  have h1 := fac_succ (j-1+j)
  have h2 := fac_succ (j-1)
  rw [ht, h, Nat.cast_add, Nat.cast_sub hj, Nat.cast_one] at h1
  rw [hk, Nat.cast_sub hj, Nat.cast_one] at h2
  rw [h1,h2]
  ring

theorem square_product {n j : ℕ} (hj : 1 ≤ j) (hn : j ≤ n) :
    2 * (∏ i ∈ (range (n+1)).erase j, |(i : ℝ)^2 - (j : ℝ)^2|) =
      fac (n-j) * fac (n+j) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [range_add_one, erase_insert notMem_range_self, Nat.sub_self]
    have hx : fac 0 = 1 := by simp [fac]
    rw [hx, one_mul, ← fac_up hj, mul_assoc, ← fac_down, ← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun i hi => ?_
    have ht : (i : ℝ) < (j : ℝ) := by exact_mod_cast mem_range.mp hi
    rw [abs_of_nonpos (by nlinarith : (i : ℝ)^2 - j^2 ≤ 0)]
    ring
  | succ n hn ih =>
    have h1 : n+1-j = n-j+1 := by omega
    have h2 : n+1+j = n+j+1 := by omega
    have h3 : (n : ℝ)+1 > (j : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hn
    have h4 : n+1 ∉ (range (n+1)).erase j :=
      fun h => notMem_range_self (mem_erase.mp h).2
    rw [range_add_one, erase_insert_of_ne (by omega : n+1 ≠ j), prod_insert h4,
      mul_left_comm, ih, h1, h2, fac_succ (n-j), fac_succ (n+j),
      Nat.cast_add, Nat.cast_sub hn, Nat.cast_add, Nat.cast_one,
      abs_of_nonneg (by nlinarith : 0 ≤ ((n : ℝ)+1)^2 - j^2)]
    ring

end PowerRecovery.Grid
