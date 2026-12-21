import ReflectedPins.RangeSplit

/-! The integer gap converts the dense-shift estimate into a weighted count of exceptional columns. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


def slack (p q C r : ℝ) := rate p q*(p-r+1)-(p-q)*C
def flatCost (p q C r : ℝ) := 8*(p-r+1)+C*(2*(p-q)+2)
def weightCost (p q C r : ℝ) := (flatCost p q C r+2*C)/slack p q C r

structure Gain (p q C r : ℝ) : Prop where
  pos : 0 < rate p q
  charge : 0 ≤ C
  openGap : 0 < slack p q C r
  spare : 0 ≤ p-r+1

namespace Rows

variable {n b d k : ℕ} {p q E C r : ℝ} (R : Rows n p q E)

/-- The integer choice follows from cap being natural and C ≤ r.
For real capacities one may use r = C+1 and a strict margin. -/
def Gap (C r : ℝ) := ∀ i, R.cap i < C → R.cap i ≤ r-1
def bad (C : ℝ) (b d : ℕ) := (range d).filter fun k => R.c b k < C

include R in
theorem flat_pos (g : Gain p q C r) : 0 ≤ flatCost p q C r := by
  have h := sub_nonneg.mpr R.qle
  have hs := g.spare
  have hp := g.charge
  unfold flatCost
  positivity

theorem single_bad (g : Gain p q C r) (hc : R.Gap C r)
    (hb : b ∈ R.S) (hd : d ≤ b) (h : R.Dense C b d) (hk : k ∈ R.bad C b d) :
    slack p q C r*k ≤ flatCost p q C r*E+2*C*R.column b k := by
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

theorem weighted_bad (g : Gain p q C r) (hc : R.Gap C r)
    (hb : b ∈ R.S) (hd : d ≤ b) (h : R.Dense C b d) :
    (∑ k ∈ R.bad C b d, (k:ℝ)) ≤ weightCost p q C r*(n*E) := by
  have hn : b ≤ n := Nat.le_of_succ_le (R.support_limit hb)
  have hs : R.bad C b d ⊆ range b := (filter_subset _ _).trans (range_mono hd)
  have hh : ((R.bad C b d).card:ℝ) ≤ n := by
    exact Nat.cast_le.mpr ((card_le_card hs).trans ((card_range _).le.trans hn))
  have h₁ := mul_le_mul_of_nonneg_right hh (mul_nonneg (R.flat_pos g) R.pos.le)
  have h₂ := (sum_le_sum_of_subset_of_nonneg hs (fun k _ _ => R.column_pos b k)).trans
    (R.columns b)
  have h₃ := sum_le_sum (s:=R.bad C b d) fun _ hk => R.single_bad g hc hb hd h hk
  rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum] at h₃
  unfold weightCost
  rw [div_mul_eq_mul_div,le_div_iff₀ g.openGap]
  linarith only [h₁,mul_le_mul_of_nonneg_left h₂ g.charge,h₃]

end Rows

end ReflectedPins
