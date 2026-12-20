import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-! A finite joint law. Marginalization never divides by an
atom, so null rows and arbitrary refinements are allowed. -/

noncomputable section
open Real
namespace MobiusOverlaps.Cuts

abbrev Atom (U V R : Type*) := U × V × R

structure Table (U V R : Type*) [Fintype U] [Fintype V] [Fintype R] where
  mass : Atom U V R → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  total : ∑ x, mass x = 1

namespace Table

variable {U V R : Type*} [Fintype U] [Fintype V] [Fintype R] (T : Table U V R)

def left (u : U) (r : R) := ∑ v, T.mass (u,v,r)

def right (v : V) (r : R) := ∑ u, T.mass (u,v,r)

def row (r : R) := ∑ u, T.left u r

theorem row_right (r : R) : ∑ v, T.right v r = T.row r := by
  unfold row left right
  exact Finset.sum_comm

theorem left_nonneg (u : U) (r : R) : 0 ≤ T.left u r :=
  Finset.sum_nonneg (fun _ _ => T.nonneg _)

theorem right_nonneg (v : V) (r : R) : 0 ≤ T.right v r :=
  Finset.sum_nonneg (fun _ _ => T.nonneg _)

theorem row_nonneg (r : R) : 0 ≤ T.row r :=
  Finset.sum_nonneg (fun _ _ => T.left_nonneg _ _)

theorem mass_left (u : U) (v : V) (r : R) : T.mass (u,v,r) ≤ T.left u r :=
  Finset.single_le_sum (f := fun a => T.mass (u,a,r)) (fun _ _ => T.nonneg _)
    (Finset.mem_univ v)

theorem mass_right (u : U) (v : V) (r : R) : T.mass (u,v,r) ≤ T.right v r :=
  Finset.single_le_sum (f := fun a => T.mass (a,v,r)) (fun _ _ => T.nonneg _)
    (Finset.mem_univ u)

theorem left_row (u : U) (r : R) : T.left u r ≤ T.row r :=
  Finset.single_le_sum (f := fun a => T.left a r) (fun _ _ => T.left_nonneg _ _)
    (Finset.mem_univ u)

theorem row_sum : ∑ r, T.row r = 1 := by
  refine Eq.trans ?_ T.total
  simp only [row,left,Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem sum_left (f : U → R → ℝ) :
    ∑ x, T.mass x * f x.1 x.2.2 = ∑ u, ∑ r, T.left u r * f u r := by
  simp only [Fintype.sum_prod_type,left,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem sum_right (f : V → R → ℝ) :
    ∑ x, T.mass x * f x.2.1 x.2.2 = ∑ v, ∑ r, T.right v r * f v r := by
  simp only [Fintype.sum_prod_type,right,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem sum_row (f : R → ℝ) :
    ∑ x, T.mass x * f x.2.2 = ∑ r, T.row r * f r := by
  rw [T.sum_left (fun _ r => f r)]
  simp only [row,Finset.sum_mul]
  exact Finset.sum_comm

theorem total_left : ∑ u, ∑ r, T.left u r = 1 := by
  rw [Finset.sum_comm]
  exact T.row_sum

theorem total_right : ∑ v, ∑ r, T.right v r = 1 := by
  rw [Finset.sum_comm]
  simp only [T.row_right,T.row_sum]

end Table
end MobiusOverlaps.Cuts
