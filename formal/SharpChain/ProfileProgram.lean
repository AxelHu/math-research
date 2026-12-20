import SharpChain.ProfileTwo

/-! A dynamic program with spans two and three. The sentinel value at
index one is below every feasible score and has no effect on the maximum. -/

noncomputable section
namespace SharpChain.Profile

open SharpChain.Separation

def unitValue (n : ℕ) : ℝ := 1 - 1/(n:ℝ)

def value (W : ℕ → ℕ) : ℕ → ℝ
  | 0 => 0
  | 1 => -2
  | 2 => unitValue (W 1)
  | j+3 => max (value W (j+1) + unitValue (W (j+2))) (value W j + 200/189)

theorem value_zero (W : ℕ → ℕ) : value W 0 = 0 := by rw [value]

theorem val_two (W : ℕ → ℕ) (i : ℕ) :
    value W i + unitValue (W (i+1)) ≤ value W (i+2) := by
  cases i with
  | zero => simp [value]
  | succ i =>
    change _ ≤ value W (i+3)
    rw [value]
    exact le_max_left _ _

theorem val_three (W : ℕ → ℕ) (i : ℕ) :
    value W i + 200/189 ≤ value W (i+3) := by
  rw [value]
  exact le_max_right _ _

theorem unit_mono {n m : ℕ} (hn : 1 ≤ n) (hm : n ≤ m) : unitValue n ≤ unitValue m := by
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  exact sub_le_sub_left (one_div_le_one_div_of_le hp (Nat.cast_le.mpr hm)) 1

theorem sharp_add_two (d : ℕ) : Path.sharp (d+2) = Path.sharp d + 1 := by
  unfold Path.sharp
  rw [show (d+2)/2 = d/2+1 by omega, show (d+2)%2 = d%2 by omega, Nat.cast_add, Nat.cast_one]
  ring

theorem count_add_two (d : ℕ) (hd : 2 ≤ d) :
    singleCount (d+2) = singleCount d + 1 := by
  unfold singleCount
  omega

/-- A tiling with the minimum number of planes gives a lower bound on
the unrestricted recurrence, even when the capacities vary by rank. -/
theorem value_floor {W : ℕ → ℕ} {k : ℕ} (hk : 1 ≤ k) (hw : ∀ j, k ≤ W j)
    (i d : ℕ) (hd : 2 ≤ d) :
    Path.sharp d - (singleCount d : ℝ)/k ≤ value W (i+d) - value W i := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    rcases d with _|_|_|_|n
    · omega
    · omega
    · have hu := (unit_mono hk (hw (i+1))).trans (le_sub_iff_add_le'.mpr (val_two W i))
      norm_num [Path.sharp,singleCount,unitValue] at hu ⊢
      exact hu
    · have hv := val_three W i
      norm_num [Path.sharp,singleCount]
      linarith only [hv]
    have ha := ih (n+2) (by omega) (by omega)
    have hb := val_two W (i+(n+2))
    have hv := unit_mono hk (hw (i+(n+2)+1))
    unfold unitValue at hv hb
    change Path.sharp (n+2+2) - (singleCount (n+2+2) : ℝ)/k ≤
      value W (i+(n+2)+2) - value W i
    rw [sharp_add_two (n+2), count_add_two (n+2) (by omega), Nat.cast_add, Nat.cast_one,
      add_div]
    linarith only [ha,hb,hv]

theorem value_pos {W : ℕ → ℕ} (hw : ∀ j, 9600 ≤ W j)
    (d : ℕ) (hd : 2 ≤ d) : 0 < value W d := by
  have hf := value_floor (by decide : 1 ≤ 9600) hw 0 d hd
  rw [Nat.zero_add,value_zero] at hf
  have hh : (1 : ℝ) ≤ ↑(d/2) := by exact_mod_cast (show 1 ≤ d/2 by omega)
  have hs : (singleCount d : ℝ) ≤ ↑(d/2) := by
    exact_mod_cast (show singleCount d ≤ d/2 by unfold singleCount; omega)
  unfold Path.sharp at hf
  norm_num only [Nat.cast_ofNat] at hf
  linarith only [hf,hh,hs,Nat.cast_nonneg (α := ℝ) (d%2)]

end SharpChain.Profile
