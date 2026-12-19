import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith

/-! Counts emitted by the degree-six verifier. The entries are
lower bounds supplied by the row computation. The kernel checks
the involution, the weighted sum and the consequences of equality. -/
open Finset
namespace BinaryTransverse

def swapLabel (w : ℕ) : ℕ := 89 * w % 99

def recorded : ℕ → ℕ × ℕ
  | 0 => (430896, 1906)
  | 1 => (431806, 1874)
  | 2 => (432672, 1721)
  | 3 => (433289, 1444)
  | 4 => (433400, 1185)
  | 5 => (433024, 1053)
  | 6 => (432169, 1056)
  | 7 => (431215, 1203)
  | 8 => (430383, 1408)
  | 9 => (430079, 1566)
  | 10 => (430257, 1786)
  | 11 => (431102, 1910)
  | 12 => (432225, 1903)
  | 13 => (433319, 1741)
  | 14 => (434071, 1451)
  | 15 => (434146, 1205)
  | 16 => (433630, 1078)
  | 17 => (432575, 1074)
  | 18 => (431373, 1218)
  | 20 => (430033, 1637)
  | 21 => (430406, 1853)
  | 22 => (431460, 1989)
  | 23 => (432850, 1905)
  | 24 => (434071, 1701)
  | 25 => (434744, 1436)
  | 26 => (434627, 1220)
  | 27 => (433897, 1071)
  | 30 => (430210, 1439)
  | 31 => (430022, 1695)
  | 32 => (430598, 1919)
  | 33 => (431881, 1993)
  | 34 => (433351, 1898)
  | 35 => (434503, 1689)
  | 36 => (434970, 1451)
  | 40 => (430830, 1222)
  | 41 => (430031, 1448)
  | 42 => (430030, 1726)
  | 43 => (430797, 1925)
  | 44 => (432159, 1980)
  | 45 => (433544, 1881)
  | 50 => (431612, 1068)
  | 51 => (430496, 1213)
  | 52 => (429898, 1456)
  | 53 => (430067, 1729)
  | 54 => (430882, 1928)
  | 60 => (432397, 1024)
  | 61 => (431214, 1029)
  | 62 => (430283, 1215)
  | 63 => (429829, 1476)
  | 70 => (432779, 1165)
  | 71 => (432037, 979)
  | 72 => (431042, 1030)
  | 80 => (432797, 1445)
  | 81 => (432526, 1172)
  | 90 => (432423, 1716)
  | _ => (0, 0)

def counts (w : ℕ) : ℕ × ℕ := recorded (min w (swapLabel w))
def bound (w : ℕ) : ℕ := (counts w).1 + (counts w).2

private def add (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => add f n + f n

private theorem add_eq (f : ℕ → ℕ) (n : ℕ) :
    add f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [add]
  | succ n ih => rw [add, ih, sum_range_succ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem label_check :
    ∀ w : Fin 99, swapLabel (swapLabel w) = w.val ∧
      (swapLabel w = w.val ↔ w.val % 9 = 0) ∧
      (w.val % 11 = 1 → swapLabel w = w.val → w.val = 45) ∧
      (counts w).1 > 0 := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem sum_check : (∑ w ∈ range 99, bound w) = 42910988 ∧ bound 45 = 435425 := by
  rw [← add_eq]
  decide +kernel

theorem sizes :
    2 * (Nat.choose 60 6 - Nat.choose 55 6) = 42148370 ∧
    2 * (Nat.choose 60 6 - Nat.choose 45 6) = 83837600 ∧
    Nat.choose 45 5 = 1221759 := by
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/-- Starting from rank lower bounds before specialization, the
surviving class forces equality in every block. -/
theorem exact_blocks (sf : ℕ → ℕ) (aug arrow nullity H : ℕ)
    (cert : ∀ w < 99, bound w ≤ sf w)
    (lift : 2 * (Nat.choose 60 6 - Nat.choose 55 6) + ∑ w ∈ range 99, sf w ≤ aug)
    (rows : arrow + 2 * (Nat.choose 60 6 - Nat.choose 45 6) = aug)
    (rk : nullity + arrow = Nat.choose 45 5)
    (survives : 0 < H) (semicontinuity : H ≤ nullity) :
    H = 1 ∧ nullity = 1 ∧ arrow = 1221758 ∧ aug = 85059358 ∧
      ∀ w < 99, sf w = bound w := by
  obtain ⟨h₁,h₂,h₃⟩ := sizes
  rw [h₁] at lift
  rw [h₂] at rows
  rw [h₃] at rk
  have low : ∀ w ∈ range 99, bound w ≤ sf w :=
    fun w hw => cert w (mem_range.mp hw)
  have total := sum_le_sum low
  have check := sum_check.1
  refine ⟨by omega, by omega, by omega, by omega, ?_⟩
  intro w hw
  by_contra ne
  have h := sum_lt_sum low ⟨w, mem_range.mpr hw, lt_of_le_of_ne (cert w hw) (Ne.symm ne)⟩
  omega

/-- In the fixed block the repeated columns and the two ideal
spaces contribute even ranks. -/
theorem locate (domain rank ideal repeated nullity : ℕ)
    (h : domain % 2 = 0) (restored : rank + 2 * ideal = bound 45 + 2 * repeated)
    (rk : nullity + rank = domain) (le : nullity ≤ 1) : nullity = 1 := by
  rw [sum_check.2] at restored
  omega

end BinaryTransverse
