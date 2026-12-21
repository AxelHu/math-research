import CutOverlaps.FirstSchedule

/-! The initial resolution is linear in the word length. Its
coefficient is chosen after the distortion and the length of
the continuation. The fine level can then be any sufficiently
large power of two, with the same constants. -/

noncomputable section
open Filter
namespace CutOverlaps.First
open Grid Phase

theorem dyadic {n : ℕ} (hn : 2 ≤ n) :
    ∃ l : ℕ, 2 ≤ l ∧ n+1 ≤ 2^l ∧ 2^l ≤ 2*n := by
  induction n, hn using Nat.le_induction with
  | base => exact ⟨2,by decide⟩
  | succ n hn ih =>
    obtain ⟨l,hl,lo,hi⟩ := ih
    by_cases h : n+1+1 ≤ 2^l
    · exact ⟨l,hl,h,by omega⟩
    refine ⟨l+1,by omega,?_⟩
    rw [pow_succ]
    omega

def Fits {n B q : ℕ} (a : Schedule n B q) (D : ℕ) (C : ℝ) : Prop :=
  ∀ i : ℕ, (i:ℝ) ≤ C*n →
    (2:ℝ)^(D*(i+1)) * period (B*n) ≤ radius (2^a.l) ∧
    (2:ℝ)^(D*(i+1)) * period (2 * 2^q) ≤ radius (2^q)

theorem uniform (D : ℕ) (C : ℝ) :
    ∃ B₀ : ℕ, ∀ B ≥ B₀, ∀ᶠ n : ℕ in atTop,
      ∀ q ≥ n, ∃ a : Schedule n B q, Fits a D C := by
  obtain ⟨c,hc⟩ := exists_nat_gt C
  refine ⟨D*(c+1)+9,?_⟩
  intro B base
  filter_upwards [eventually_ge_atTop (8*B)] with n large
  intro q later
  have big : 6 ≤ n := by omega
  obtain ⟨l,two,growth,short⟩ := dyadic (by omega : 2 ≤ n)
  have lb := Nat.mul_le_mul_right n base
  rw [Nat.add_mul] at lb
  have left : 2^l ≤ B*n := by omega
  have right : B*n ≤ 2^q :=
    (Nat.mul_le_mul_right n (by omega : B ≤ n)).trans
      ((square_le (by omega : 4 ≤ n)).trans (Nat.pow_le_pow_right (by decide) later))
  refine ⟨⟨big,later,l,two,growth,short,left,right⟩,?_⟩
  intro i len
  have h : i ≤ c*n := by
    exact_mod_cast len.trans (mul_le_mul_of_nonneg_right hc.le (Nat.cast_nonneg _))
  constructor
  · apply gap (rfl : 2^l = (2:ℕ)^l)
    have b : i+1 ≤ (c+1)*n := by rw [Nat.add_mul]; omega
    have r := Nat.mul_le_mul_left D b
    rw [←Nat.mul_assoc] at r
    have t := l.lt_two_pow_self
    omega
  apply gap (rfl : 2^q = (2:ℕ)^q)
  have r := gap_linear (D := D) (by omega : 8 * (D*(c+1)+9) ≤ q)
    (h.trans (Nat.mul_le_mul_left c later))
  have t : low q ≤ 2^q := Nat.div_le_self _ _
  omega

end CutOverlaps.First
