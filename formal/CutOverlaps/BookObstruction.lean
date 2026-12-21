import CutOverlaps.BookEligible

/-! The multiplicity bound on the sum of independent
draws prevents a long list of eligible pairs with small
directed overlaps. -/

noncomputable section
open Finset
namespace CutOverlaps.Dictionary.Scale

variable {E I : Type*} [AddCommMonoid E] [Fintype I] {g : Gauge E}
    {B ε : ℝ} {n : ℕ} {v : I → E} (s : Scale g B ε)

theorem hard (size : (Fintype.card I:ℝ) ≤ B*n) (enough : g.C s.m ≤ ε*s.m*n/4)
    (x : Fin s.m → Entry E) (h : ∀ i, s.Eligible v n (x i))
    (low : ∀ i j, i < j → s.Free n (x i) (x j)) : False := by
  let d (i) := (x i).law
  have lower : (s.m:ℝ)*(ε*n) ≤ ∑ i, (d i).information := by
    simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
      (sum_le_sum (s := univ) (fun i _ => (h i).2.2.1))
  have upper := g.adding s.m s.pos d (fun i => (h i).2.1)
  have sum : sumEntropy d ≤ ε*s.m*n/4 := by
    have nn := div_nonneg
      (Real.log_nonneg (show 1 ≤ (s.m:ℝ)+1 by simp)) log_two_pos.le
    refine (independent v (d := d) (fun i => (h i).1)).trans
      ((mul_le_mul_of_nonneg_right size nn).trans ?_)
    linarith only [mul_le_mul_of_nonneg_right s.cheap (Nat.cast_nonneg n)]
  have high := s.cost size x h low
  have extra : g.C s.m * collisions g.d d ≤ ε*s.m*n/4 := by
    refine (mul_le_mul_of_nonneg_left high (zero_le_one.trans (g.cost s.m))).trans ?_
    unfold W
    linarith only [mul_le_mul_of_nonneg_right s.margin (Nat.cast_nonneg n)]
  linarith only [lower,upper,sum,extra,enough,g.cost s.m]

theorem cover (size : (Fintype.card I:ℝ) ≤ B*n) (enough : g.C s.m ≤ ε*s.m*n/4) :
    ∃ k : ℕ, k < s.m ∧ ∃ x : Fin k → Entry E, (∀ i, s.Eligible v n (x i)) ∧
      ∀ y, s.Eligible v n y → ∃ i, s.delta*n ≤ g.spend (x i).law y.mask := by
  obtain ⟨k,lt,x,h,all⟩ :=
    greedy (s.Eligible v n) (s.Free n) s.m (s.hard size enough)
  refine ⟨k,lt,x,h,?_⟩
  intro y ok
  obtain ⟨i,hi⟩ := all y ok
  exact ⟨i,le_of_not_gt hi⟩

end CutOverlaps.Dictionary.Scale
