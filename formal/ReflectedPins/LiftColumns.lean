import ReflectedPins.LiftDensity

/-! Integer capacity failures with a different coefficient in the lower bound for the available shifts. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

open Shear

namespace Rows

variable {n b v d k : ℕ} {p q E C D r s t : ℝ} (R : Rows n p q E)

def liftCost (n : ℕ) (p q E C D r : ℝ) := C*(weightCost p q D r+2)*√(n*E)+2*E

theorem lift_single (g : Gain p q D r) (hc : R.Gap C r)
    (hb : b ∈ R.S) (hd : d ≤ b) (h : R.Dense D b d) (hk : k ∈ R.bad C b d) :
    slack p q D r*k ≤ flatCost p q D r*E+2*D*R.column b k := by
  obtain ⟨hm,hh⟩ := mem_filter.mp hk
  have hx := mem_range.mp hm
  have hr : R.c b k ≤ r-1 := hc _ hh
  have he : 2*(p-r+1)*(R.stations b k).card ≤ (p-q)*(k+2:ℝ)+2*E+2*R.column b k := by
    apply le_trans _ (R.parity hb (hx.trans_le hd))
    exact mul_le_mul_of_nonneg_right (by linarith only [hr]) (Nat.cast_nonneg _)
  have hv := mul_nonneg (mul_nonneg g.charge (sub_nonneg.mpr R.qle)) (sub_nonneg.mpr R.size)
  unfold slack flatCost
  linarith only [mul_le_mul_of_nonneg_left (h k hx) g.spare,
    mul_le_mul_of_nonneg_left he g.charge,hv]

theorem lift_total (g : Gain p q D r) (hc : R.Gap C r)
    (hb : b ∈ R.S) (hd : d ≤ b) (h : R.Dense D b d) :
    (∑ k ∈ R.bad C b d, (k:ℝ)) ≤ weightCost p q D r*(n*E) := by
  have hn : b ≤ n := Nat.le_of_succ_le (R.support_limit hb)
  have hs : R.bad C b d ⊆ range b := (filter_subset _ _).trans (range_mono hd)
  have hh : ((R.bad C b d).card:ℝ) ≤ n := by
    exact Nat.cast_le.mpr ((card_le_card hs).trans ((card_range _).le.trans hn))
  have h₁ := mul_le_mul_of_nonneg_right hh (mul_nonneg (R.flat_pos g) R.pos.le)
  have h₂ := (sum_le_sum_of_subset_of_nonneg hs (fun k _ _ => R.column_pos b k)).trans
    (R.columns b)
  have h₃ := sum_le_sum (s:=R.bad C b d) fun _ hk => R.lift_single g hc hb hd h hk
  rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum] at h₃
  unfold weightCost
  rw [div_mul_eq_mul_div,le_div_iff₀ g.openGap]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ g.charge,h₃]

theorem lift_floor (hn : 0 ≤ C) (g : Gain p q D r) (hc : R.Gap C r)
    (hb : b ∈ R.S) (hd : d ≤ b) (h : R.Dense D b d) :
    (∑ k ∈ range d, R.penalty C b k) ≤ (C*(weightCost p q D r+2))*√(n*E) := by
  have hw := R.lift_total g hc hb hd h
  have hh : ((R.bad C b d).card:ℝ) ≤ (weightCost p q D r+2)*√(n*E) := by
    apply bounded_count _ (R.large hb)
    rw [sq_sqrt (mul_nonneg (Nat.cast_nonneg _) R.pos.le)]
    exact hw
  have he (k : ℕ) (_ : k ∈ range d) :
      R.penalty C b k ≤ if R.c b k < C then C else 0 := by
    unfold penalty
    split
    · exact max_le (sub_le_self _ (R.nonneg _)) hn
    · rename_i hn
      exact max_le (sub_nonpos.mpr (le_of_not_gt hn)) le_rfl
  have hk := sum_le_sum he
  rw [←sum_filter,sum_const,nsmul_eq_mul] at hk
  unfold bad at hh
  linarith only [hk,mul_le_mul_of_nonneg_left hh hn]

theorem lift_block (hn : 0 ≤ C) (g : Gain p q D r) (hc : R.Gap C r)
    (hb : b ∈ R.S) (hd : d ≤ b) (h : R.Dense D b d)
    (hv : v ≤ b) (hx : b-d ≤ v)
    (move : d = b ∨ ∃ u ∈ R.S, u ≤ b ∧ d = shift b u) :
    R.loss C b ≤ C*R.M v-R.early v+liftCost n p q E C D r := by
  have hh := R.terminal C hv hx
  rw [sum_Ico_eq_sub R.spare hv] at hh
  unfold loss early liftCost
  linarith only [hh,R.cancel C hd move,R.lift_floor hn g hc hb hd h,R.account hb]

end Rows

end ReflectedPins
