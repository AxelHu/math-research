import ReflectedPins.Excursion

/-! Exact multiplicity of the comparison windows. The endpoints fit inside u+1 slots even for odd prefixes. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

open Shear

namespace Rows

variable {n p b u v a j N K : ℕ} {q E δ ε T : ℝ} (R : Rows n p q E)


def covers (a y j : ℕ) := y ≤ j+a ∧ j+2 ≤ y+a

def spread (u y : ℕ) :=
  ∑ j ∈ range n, if covers (radius u) y j then R.zeta j else 0

theorem spread_nn (u y : ℕ) : 0 ≤ R.spread u y := by
  apply sum_nonneg
  intro j _
  split
  · exact R.zeta_pos j
  · exact le_rfl

theorem width_bound (u j n : ℕ) :
    ((range n).filter fun y => covers (radius u) y j).card ≤ u+1 := by
  let a := radius u
  have hh : (range n).filter (fun y => covers a y j) ⊆ Ico (j+2-a) (j+a+1) := by
    intro y hy
    obtain ⟨_,hv⟩ := mem_filter.mp hy
    unfold covers at hv
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  apply le_trans (card_le_card hh)
  rw [Nat.card_Ico]
  have : 2*a-1 ≤ u+1 := radius_double u
  omega

theorem spread_sum (u : ℕ) : (∑ y ∈ range n, R.spread u y) ≤ (u+1:ℕ)*R.top n := by
  have hh : (∑ j ∈ range n, R.zeta j) = R.top n := by
    simpa only [seg,zero_add,R.top_zero,sub_zero] using R.full_price 0 n
  unfold spread
  rw [sum_comm,←hh,mul_sum]
  apply sum_le_sum
  intro j _
  rw [←sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (width_bound u j n)) (R.zeta_pos j)

theorem spread_window {y : ℕ} (hu : u < b) (hb : b ≤ n)
    (hl : b+1-radius u ≤ y) (hr : y ≤ b) :
    R.top b-R.top (b-radius u) ≤ R.spread u y := by
  have ha : radius u ≤ b := (radius_small u).trans hu
  have hw := R.full_price (b-radius u) (radius u)
  rw [Nat.sub_add_cancel ha] at hw
  rw [←hw,spread,←sum_filter]
  apply inject_sum (fun j => b-radius u+j) R.zeta (fun _ _ => R.zeta_pos _)
  · intro j hj
    have he := mem_range.mp hj
    apply mem_filter.mpr
    exact ⟨mem_range.mpr (by omega),by unfold covers;omega⟩
  · exact fun _ _ _ _ he => Nat.add_left_cancel he

def smoothPrice (u : ℕ) (x W : ℝ) (y : ℕ) := (R.spread u y+W)/(x*(u+1:ℕ))

theorem smoothPrice_nn {x W : ℝ} (hx : 0 < x) (hw : 0 ≤ W) (u y : ℕ) :
    0 ≤ R.smoothPrice u x W y :=
  div_nonneg (add_nonneg (R.spread_nn u y) hw) (by positivity)

theorem starved {x W : ℝ} (hx : 0 < x) (hu : u < b) (hb : b ≤ n)
    (hl : ¬R.Lower b u (R.cutPrice b u x W)) :
    Starved R.S (R.smoothPrice u x W) b := by
  unfold Lower at hl
  push Not at hl
  obtain ⟨l,h₁,h₂,h₃⟩ := hl
  have hr : l ≤ b := h₂.trans ((radius_small u).trans hu)
  refine ⟨l,h₁,by omega,h₃.le.trans ?_⟩
  have hh := sum_le_sum (s:=range l) fun j hj => show
      R.cutPrice b u x W ≤ R.smoothPrice u x W (b+1-l+j) by
    have := mem_range.mp hj
    exact div_le_div_of_nonneg_right
      (add_le_add (R.spread_window hu hb (by omega) (by omega)) le_rfl) (by positivity)
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm] at hh
  exact hh

end Rows

end ReflectedPins
