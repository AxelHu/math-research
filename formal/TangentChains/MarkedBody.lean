import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The nested ball body of Section 9, expressed as a Minkowski sum
of coordinate balls. The center of the first interval is e₀. -/

noncomputable section
namespace TangentChains.Marked

open scoped Classical

abbrev Vec (n : ℕ) := Fin n → ℝ

variable {n : ℕ}

def center (i : Fin n) : ℝ := if i.val = 0 then 1 else 0

def orientation (i : Fin n) : ℝ := if i.val = 0 then -1 else 1

def mark (i : Fin n) : ℝ := center i + orientation i

def row (i j : Fin n) : ℝ := if j = i then orientation i else 0

def sq (z : Vec n) : ℝ := ∑ j, (z j)^2

def pairing (u z : Vec n) : ℝ := ∑ j, u j * z j

def InLayer (i : Fin n) (z : Vec n) : Prop :=
  sq z ≤ 1 ∧ ∀ j, i < j → z j = 0

def body (n : ℕ) : Set (Vec n) :=
  {y | ∃ z : Fin n → Vec n, (∀ i, InLayer i (z i)) ∧ ∀ j, y j = center j + ∑ i, z i j}

def form (i : Fin n) (s : ℝ) (y : Vec n) : ℝ := if i.val = 0 then y i else s - y i

theorem orientation_sq (i : Fin n) : (orientation i)^2 = 1 := by
  unfold orientation
  split <;> norm_num

theorem row_sq (i : Fin n) : sq (row i) = 1 := by
  rw [sq,Finset.sum_eq_single i]
  · simpa [row] using orientation_sq i
  · intro j _ hj
    simp [row,hj]
  · simp

theorem row_pair (i : Fin n) (z : Vec n) : pairing (row i) z = orientation i * z i := by
  simp [pairing,row]

theorem mark_mem : (mark : Vec n) ∈ body n := by
  refine ⟨row,fun i => ⟨(row_sq i).le,fun j hij => if_neg hij.ne'⟩,?_⟩
  intro j
  simp [mark,row]

theorem sq_formula (u z : Vec n) : sq (u - z) = sq u - 2 * pairing u z + sq z := by
  simp only [sq,pairing,Pi.sub_apply,Finset.mul_sum,← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem unit_pair {u z : Vec n} (hu : sq u = 1) (hz : sq z ≤ 1) :
    pairing u z ≤ 1 ∧ (1 ≤ pairing u z → z = u) := by
  have hn : 0 ≤ sq (u-z) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he := sq_formula u z
  refine ⟨by linarith only [hu,hz,hn,he],?_⟩
  intro h
  have hh : sq (u-z) = 0 := by linarith only [hu,hz,hn,he,h]
  funext j
  have hv := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hh j
    (Finset.mem_univ j)
  exact (sub_eq_zero.mp (sq_eq_zero_iff.mp hv)).symm

end TangentChains.Marked
