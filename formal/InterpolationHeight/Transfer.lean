import Mathlib.Data.Rat.Lemmas
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Exact denominators for the alternating extremizer

The input is the concrete integer transfer matrix M = 1536 T, in the
order of the eight slots in the paper. The separate rational checker
reconstructs this matrix directly from the seven interpolation sites.
-/
namespace InterpolationHeight.Transfer

structure State where
  x0 : ℤ
  x1 : ℤ
  x2 : ℤ
  x3 : ℤ
  x4 : ℤ
  x5 : ℤ
  x6 : ℤ
  x7 : ℤ
  deriving DecidableEq

def seed : State := ⟨0, 0, 1, 0, 0, 0, 0, 0⟩

/-- Multiplication by M on column vectors. -/
def step (v : State) : State :=
  ⟨384 * v.x0 + 720 * v.x1 + 960 * v.x2 - 120 * v.x4 - 64 * v.x6 - 24 * v.x7,
   1536 * v.x0,
   2448 * v.x0 + 198 * v.x1 + 3336 * v.x2 - 801 * v.x4 + 576 * v.x5 + 72 * v.x6 + 147 * v.x7,
   5760 * v.x0 - 3600 * v.x1 - 4800 * v.x2 + 600 * v.x4 - 192 * v.x6 + 120 * v.x7,
   1536 * v.x3,
   15840 * v.x0 + 4500 * v.x1 + 21360 * v.x2 - 4590 * v.x4 + 1920 * v.x5 + 240 * v.x6 + 618 * v.x7,
   1536 * v.x7,
   18720 * v.x0 - 3060 * v.x1 + 11280 * v.x2 - 3330 * v.x4 + 1152 * v.x5 + 1680 * v.x6 + 870 * v.x7⟩

/-- Multiplication by M on row vectors. -/
private def pull (v : State) : State :=
  ⟨384 * v.x0 + 1536 * v.x1 + 2448 * v.x2 + 5760 * v.x3 + 15840 * v.x5 + 18720 * v.x7,
   720 * v.x0 + 198 * v.x2 - 3600 * v.x3 + 4500 * v.x5 - 3060 * v.x7,
   960 * v.x0 + 3336 * v.x2 - 4800 * v.x3 + 21360 * v.x5 + 11280 * v.x7,
   1536 * v.x4,
   -120 * v.x0 - 801 * v.x2 + 600 * v.x3 - 4590 * v.x5 - 3330 * v.x7,
   576 * v.x2 + 1920 * v.x5 + 1152 * v.x7,
   -64 * v.x0 + 72 * v.x2 - 192 * v.x3 + 240 * v.x5 + 1680 * v.x7,
   -24 * v.x0 + 147 * v.x2 + 120 * v.x3 + 618 * v.x5 + 1536 * v.x6 + 870 * v.x7⟩

private def pair (u v : State) : ℤ :=
  u.x0 * v.x0 + u.x1 * v.x1 + u.x2 * v.x2 + u.x3 * v.x3 + u.x4 * v.x4 + u.x5 * v.x5 + u.x6 * v.x6 + u.x7 * v.x7

private theorem adjoint (u v : State) : pair (pull u) v = pair u (step v) := by
  simp only [pair, pull, step]
  ring

def readout : ℕ → State → ℤ
  | 0, v => v.x2
  | n+1, v => readout n (step v)

private def row : ℕ → State
  | 0 => seed
  | n+1 => pull (row n)

private theorem apply_row (n : ℕ) (v : State) : readout n v = pair (row n) v := by
  induction n generalizing v with
  | zero => simp [row, seed, readout, pair]
  | succ n ih => rw [readout, ih, row, adjoint]

-- Check one multiplication at a time so the kernel never expands a high
-- matrix power into a tree of repeated arithmetic operations.
private theorem row1 : row 1 =
    ⟨2448, 198,
     3336, 0,
     -801, 576,
     72, 147⟩ := by
  rw [row]
  decide +kernel

private theorem row2 : row 2 =
    ⟨21286368, 4565268,
     27440496, -1230336,
     -6099246, 3196800,
     468720, 1026090⟩ := by
  rw [row, row1]
  decide +kernel

private theorem row3 : row 3 =
    ⟨145119532608, 36434377368,
     197739963936, -9368441856,
     -43362594756, 23125637376,
     3340675872, 6963514380⟩ := by
  rw [row, row2]
  decide +kernel

private theorem row4 : row 4 =
    ⟨1038461396012928, 260121981207888,
     1416455848460736, -66604945545216,
     -310760298580536, 166321411554816,
     23997225281472, 49941872441640⟩ := by
  rw [row, row3]
  decide +kernel

private theorem row5 : row 5 =
    ⟨7451598981031504128, 1863552489412565088,
     10157893061207031936, -477327818619703296,
     -2228881183732997136, 1192748715951399936,
     172130925764138112, 358399142151436080⟩ := by
  rw [row, row4]
  decide +kernel

private theorem row6 : row 6 =
    ⟨53443316212784179158528, 13365462086290512468288,
     72851294699541579937536, -3423561498213883600896,
     -15985246660503642906336, 8553899749640392636416,
     1234483157438621667072, 2570411628321743890080⟩ := by
  rw [row, row5]
  decide +kernel

private theorem row7 : row 7 =
    ⟨383283716101504035077219328, 95855654708001053345225088,
     522476139693158221742055936, -24553338870533595504132096,
     -114643092471956046544643136, 61346947462072152867311616,
     8853472263900095908803072, 18434407643683528633202880⟩ := by
  rw [row, row6]
  decide +kernel

private theorem row8 : row 8 =
    ⟨2748837349578023541560443926528, 687458547375902267260701996288,
     3747099712062992348053767822336, -176091790036924487492571856896,
     -822198503453097709136658289536, 439968833195961094214112239616,
     63495437522839228849214979072, 132208064262909937992539710080⟩ := by
  rw [row, row7]
  decide +kernel

private theorem row_recurrence (n : ℕ) (v : State) :
    readout (n + 8) v = 6 * (
      1085 * 1536^0 * readout (n + 7) v +
      852 * 1536^1 * readout (n + 6) v -
      1500 * 1536^2 * readout (n + 5) v -
      396 * 1536^3 * readout (n + 4) v +
      285 * 1536^4 * readout (n + 3) v -
      200 * 1536^5 * readout (n + 2) v +
      130 * 1536^6 * readout (n + 1) v) := by
  induction n generalizing v with
  | zero =>
    simp only [Nat.zero_add, apply_row, pair, row1, row2, row3, row4, row5, row6, row7, row8]
    ring
  | succ n ih => exact ih (step v)

private theorem initial (n : ℕ) (hn : n < 7) :
    ∃ a : ℤ, a % 8 = 4 ∧ readout (n+1) seed = 6^(n+1) * a := by
  have cases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rw [apply_row]
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals norm_num only [Nat.reduceAdd]
  · exact ⟨556, by decide, by norm_num [row1, pair, seed]⟩
  · exact ⟨762236, by decide, by norm_num [row2, pair, seed]⟩
  · exact ⟨915462796, by decide, by norm_num [row3, pair, seed]⟩
  · exact ⟨1092944327516, by decide, by norm_num [row4, pair, seed]⟩
  · exact ⟨1306313408077036, by decide, by norm_num [row5, pair, seed]⟩
  · exact ⟨1561456076379063356, by decide, by norm_num [row6, pair, seed]⟩
  · exact ⟨1866412821834841612876, by decide, by norm_num [row7, pair, seed]⟩

/-- The scaled scalar is integral but never divisible by eight. -/
theorem residue (n : ℕ) :
    ∃ a : ℤ, a % 8 = 4 ∧ readout (n+1) seed = 6^(n+1) * a := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 7
    · exact initial n small
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 7 ≤ n by omega)
    obtain ⟨a1, r1, h1⟩ := ih (n + 0) (by omega)
    obtain ⟨a2, r2, h2⟩ := ih (n + 1) (by omega)
    obtain ⟨a3, r3, h3⟩ := ih (n + 2) (by omega)
    obtain ⟨a4, r4, h4⟩ := ih (n + 3) (by omega)
    obtain ⟨a5, r5, h5⟩ := ih (n + 4) (by omega)
    obtain ⟨a6, r6, h6⟩ := ih (n + 5) (by omega)
    obtain ⟨a7, r7, h7⟩ := ih (n + 6) (by omega)
    refine ⟨1085 * 256^0 * a7 +
      852 * 256^1 * a6 -
      1500 * 256^2 * a5 -
      396 * 256^3 * a4 +
      285 * 256^4 * a3 -
      200 * 256^5 * a2 +
      130 * 256^6 * a1, ?_, ?_⟩
    · norm_num
      omega
    · rw [show n + 7 + 1 = n + 8 by omega, row_recurrence]
      rw [h7, h6, h5, h4, h3, h2, h1]
      ring

/-- This is the (2,2) entry of T^n. -/
def value (n : ℕ) : ℚ := (readout n seed : ℚ) / 1536 ^ n

theorem denominator (n : ℕ) : (value (n+1)).den = 64 * 256 ^ n := by
  obtain ⟨a, ha, h⟩ := residue n
  let b : ℤ := a / 4
  have ab : a = 4 * b := by dsimp [b]; omega
  have odd : b.natAbs.Coprime 2 := by
    apply Nat.Coprime.symm
    apply Nat.prime_two.coprime_iff_not_dvd.mpr
    rw [← Int.natCast_dvd]
    norm_num
    omega
  let d : ℕ := 64 * 256 ^ n
  have cop : b.natAbs.Coprime (d : ℤ).natAbs := by
    rw [Int.natAbs_natCast]
    exact (odd.pow_right 6).mul_right ((odd.pow_right 8).pow_right n)
  have dpos : (0 : ℤ) < d := by dsimp [d]; positivity
  have exact_value : value (n+1) = (b : ℚ) / ((d : ℤ) : ℚ) := by
    rw [value, h, ab]
    dsimp [d]
    push_cast
    rw [show (1536 : ℚ) = 6 * 256 by norm_num, mul_pow, pow_succ 256]
    field_simp
    ring
  rw [exact_value]
  exact_mod_cast Rat.den_div_eq_of_coprime dpos cop

end InterpolationHeight.Transfer
