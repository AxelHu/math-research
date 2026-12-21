import ReflectedPins.Deficit

/-! The monotone envelope of the actual finite charges, including any jumps across gaps. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

open Shear

namespace Rows

variable {n p b u v a j N K : ℕ} {q E δ ε T : ℝ} (R : Rows n p q E)

def past (i : ℕ) := if i ∈ R.S then R.z i else 0
def top (j : ℕ) := (range (j+1)).sup' (nonempty_range_iff.mpr (Nat.succ_ne_zero j)) R.past
def zeta (i : ℕ) := R.top (i+1)-R.top i

theorem past_zero : R.past 0 = 0 :=
  if_neg (fun h => by have := R.start 0 h;omega)

theorem top_mem (j : ℕ) : ∃ i ≤ j, R.top j = R.past i := by
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup' (s:=range (j+1))
    (nonempty_range_iff.mpr (Nat.succ_ne_zero j)) R.past
  exact ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),he⟩

theorem past_le {i j : ℕ} (h : i ≤ j) : R.past i ≤ R.top j :=
  le_sup' R.past (mem_range.mpr (Nat.lt_succ_of_le h))

theorem top_zero : R.top 0 = 0 := by
  obtain ⟨i,hi,he⟩ := R.top_mem 0
  rwa [Nat.eq_zero_of_le_zero hi,R.past_zero] at he

theorem rising : Monotone R.top := by
  intro i j h
  obtain ⟨k,hk,he⟩ := R.top_mem i
  exact he.le.trans (R.past_le (hk.trans h))

theorem zeta_pos (i : ℕ) : 0 ≤ R.zeta i := sub_nonneg.mpr (R.rising (Nat.le_succ _))

theorem full_price (a j : ℕ) :
    seg R.zeta a j = R.top (a+j)-R.top a := by
  have hh := sum_range_sub (fun k => R.top (a+k)) j
  simp only [←add_assoc,add_zero] at hh
  exact hh

theorem top_nonneg (j : ℕ) : 0 ≤ R.top j :=
  R.top_zero.ge.trans (R.rising (Nat.zero_le _))

theorem top_ge (hb : b ∈ R.S) : R.z b ≤ R.top b := by
  have hh := R.past_le (le_refl b)
  rwa [past,if_pos hb] at hh

theorem past_rise (hp : 0 ≤ rate p q) (hb : b ∈ R.S) (hv : v ≤ b) :
    R.z v ≤ R.z b+2*E := by
  rcases le_total b (2*v) with h|h
  · have hx : (0:ℝ) ≤ (b:ℝ)-v := sub_nonneg.mpr (Nat.cast_le.mpr hv)
    linarith only [R.near hb hv h,mul_nonneg hp hx]
  have he := R.early_mono h
  have hu := R.entry (h.trans (Nat.le_of_succ_le (R.support_limit hb)))
  have hc := sum_nonneg (s:=range b) (fun k _ => show 0 ≤ R.credit b k from le_max_right _ _)
  unfold early at he
  linarith only [he,hu,hc,R.account hb,mul_nonneg hp (Nat.cast_nonneg (α:=ℝ) v)]

theorem last_top (hp : 0 ≤ rate p q) (hb : b ∈ R.S) (hmax : ∀ i ∈ R.S, i ≤ b) :
    R.top n ≤ R.z b+2*E := by
  obtain ⟨i,_,he⟩ := R.top_mem n
  rw [he,past]
  split
  · rename_i hi
    exact R.past_rise hp hb (hmax i hi)
  · linarith only [R.z_lower hb,R.pos]

end Rows

end ReflectedPins
