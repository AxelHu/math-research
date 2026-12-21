import CutOverlaps.BookGreedy

/-! Eligibility consists of a large entropy, a small
tail, and support on sums from the common dictionary. -/

noncomputable section
open Finset
namespace CutOverlaps.Dictionary

structure Entry (E : Type*) where
  law : Law E
  mask : Finset ℤ

namespace Scale
variable {E I : Type*} [AddCommMonoid E] [Fintype I] {g : Gauge E}
    {B ε : ℝ} {n : ℕ} (s : Scale g B ε)

def Eligible (v : I → E) (n : ℕ) (x : Entry E) :=
  Fits v x.law ∧ g.valid x.law ∧ ε*n ≤ x.law.information ∧
    g.tail x.law x.mask < s.delta*n

def Free (n : ℕ) (x y : Entry E) :=
  g.spend y.law x.mask < s.delta*n

theorem budget {v : I → E} (size : (Fintype.card I:ℝ) ≤ B*n)
    {p : Law E} (fit : Fits v p) :
    g.K*p.information ≤ s.W*n := by
  rw [W,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((bound v fit).trans size) (zero_le_one.trans g.large)

theorem pairs {v : I → E} (size : (Fintype.card I:ℝ) ≤ B*n)
    {x y : Entry E} (hx : s.Eligible v n x) (hy : s.Eligible v n y)
    (small : s.Free n x y) :
    overlap g.d x.law y.law ≤ 4*s.q*s.W*n :=
  g.small hx.2.1 hy.2.1 x.mask s.small (s.budget size hx.1)
    (s.budget size hy.1) hx.2.2.2.le (le_of_lt small)

theorem cost {v : I → E} (size : (Fintype.card I:ℝ) ≤ B*n)
    {k : ℕ} (x : Fin k → Entry E) (h : ∀ i, s.Eligible v n (x i))
    (low : ∀ i j, i < j → s.Free n (x i) (x j)) :
    collisions g.d (fun i => (x i).law) ≤ (k:ℝ)*(k*(4*s.q*s.W*n)) := by
  let t := 4*s.q*s.W*n
  have positive := s.small
  have pw := zero_lt_one.trans_le s.one
  have nn : 0 ≤ t := by unfold t; positivity
  refine le_trans (b := ∑ _ : Fin k, ∑ _ : Fin k, t) ?_ (by simp [t])
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  split
  next lt => exact s.pairs size (h i) (h j) (low i j lt)
  exact nn

end Scale
end CutOverlaps.Dictionary
