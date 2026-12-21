import ReflectedPins.Band

/-! Encoding the integer capacities and active positions as bounded coordinates. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

namespace Shear

namespace Band

variable {n p i j k a b l L : ℕ} {q E δ τ ρ : ℝ} (D : Band n p q E)

def B (i j : ℕ) : ℝ := if (i:ℝ)+1 ≤ D.c j then 1 else 0
def signal (j : ℕ) := if j = 0 then D.P else D.B (j-1)
def gain (ρ : ℝ) (j : ℕ) := ρ*D.P j - (D.U (j+1)-D.U j)

theorem B_unit (i : ℕ) : UnitData (D.B i) := by
  intro j
  unfold B
  split <;> norm_num

theorem signals (i : ℕ) : UnitData (D.signal i) := by
  unfold signal
  split
  · exact D.activity
  · exact D.B_unit _

theorem B_zero (h : D.B i j ≠ 1) : D.c j ≤ i := by
  obtain ⟨r,hr⟩ := D.integral j
  have hn : D.c j < (i:ℝ)+1 := lt_of_not_ge fun hv => h (if_pos hv)
  rw [hr] at hn ⊢
  have hh : r < i+1 := by exact_mod_cast hn
  exact Nat.cast_le.mpr (by omega)

theorem B_layers (j : ℕ) : (∑ i ∈ range p, D.B i j) = D.c j := by
  obtain ⟨r,hr⟩ := D.integral j
  have hr' : r ≤ p := Nat.cast_le.mp (hr.ge.trans (D.cost j).2)
  have he : (range p).filter (fun i : ℕ => (i:ℝ)+1 ≤ D.c j) = range r := by
    ext i
    simp only [mem_filter,mem_range,hr]
    have hh : (i:ℝ)+1 ≤ (r:ℝ) ↔ i+1 ≤ r := by norm_cast
    rw [hh]
    omega
  unfold B
  rw [←sum_filter,he,sum_const,card_range,nsmul_eq_mul,mul_one,hr]

theorem layers (a l : ℕ) : (∑ i ∈ range p, seg (D.B i) a l) = seg D.c a l := by
  unfold seg
  rw [sum_comm]
  simp only [D.B_layers]

theorem field (hρ : ρ ≤ 1) (ht : 0 < τ) (ht' : τ*((p+1:ℕ):ℝ) ≤ 1) :
    Field (p+1) D.signal (D.gain ρ) τ := by
  refine ⟨fun i _ => D.signals i,?_,ht,ht'⟩
  intro i
  unfold gain
  have hw := mul_le_mul_of_nonneg_right hρ (D.activity i).1
  linarith only [hw,(D.activity i).2,D.mono (Nat.le_succ i)]

theorem gain_sum (ρ : ℝ) (a l : ℕ) :
    seg (D.gain ρ) a l = ρ*seg D.P a l - (D.U (a+l)-D.U a) := by
  unfold seg gain
  rw [sum_sub_distrib,←mul_sum]
  have hh := sum_range_sub (fun j => D.U (a+j)) l
  simp only [add_zero,←add_assoc] at hh
  rw [hh]

theorem gain_bound (hρ : ρ ≤ 1) (a l : ℕ) : seg (D.gain ρ) a l ≤ l := by
  have hf : 0 ≤ seg D.P a l := seg_nn D.activity _ _
  rw [D.gain_sum]
  linarith only [mul_le_mul_of_nonneg_right hρ hf,seg_unit D.activity a l,
    D.mono (Nat.le_add_right a l)]

end Band

end Shear

end ReflectedPins
