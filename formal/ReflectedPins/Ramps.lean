import ReflectedPins.Signals

/-! Buffered rank levels. The derivative loss in variation is explicit and no indicator limit is used. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

namespace Shear

def ramp (δ : ℝ) (i : ℕ) (x : ℝ) := min (max ((x-(i+δ))/δ) 0) 1

variable {i k : ℕ} {δ x y : ℝ}

theorem ramp_unit (δ : ℝ) (i : ℕ) (x : ℝ) : 0 ≤ ramp δ i x ∧ ramp δ i x ≤ 1 :=
  ⟨le_min (le_max_right _ _) zero_le_one,min_le_right _ _⟩

theorem ramp_active (hd : 0 < δ) (h : 0 < ramp δ i x) : (i:ℝ)+δ < x := by
  have hv := h.trans_le (min_le_left _ _)
  by_contra! he
  exact hv.not_ge (max_le (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) hd.le) le_rfl)

theorem ramp_full (hd : 0 < δ) (h : (i:ℝ)+2*δ ≤ x) : ramp δ i x = 1 := by
  have hh : 1 ≤ (x-(i+δ))/δ := (le_div_iff₀ hd).mpr (by linarith only [h])
  exact min_eq_right (hh.trans (le_max_left _ _))

theorem ramp_diff (hd : 0 < δ) (i : ℕ) (x y : ℝ) :
    |ramp δ i x-ramp δ i y| ≤ |x-y|/δ := by
  have hw (a b : ℝ) : |max a 0 - max b 0| ≤ |a-b| := by
    have ha := le_abs_self (a-b)
    have hb := neg_le_abs (a-b)
    rcases le_total a 0 with hx|hx <;> rcases le_total b 0 with hy|hy <;>
      simp only [max_eq_left hx,max_eq_left hy,max_eq_right hx,max_eq_right hy] <;>
      first | exact le_rfl | (apply abs_le.mpr; constructor <;> linarith only [hx,hy,ha,hb])
  apply le_trans (cap_diff _ _ _)
  apply le_trans (hw _ _)
  rw [←sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hd]

theorem ramp_layers (hd : 0 < δ) (hx : x ≤ k) :
    x-2*δ ≤ ∑ i ∈ range k, ramp δ i x := by
  let r := ⌈x-2*δ⌉₊
  have hr : r ≤ k := Nat.ceil_le.mpr (by linarith only [hx,hd])
  have he : (∑ i ∈ range r, ramp δ i x) = (r:ℝ) := by
    calc
      _ = ∑ _ ∈ range r, (1:ℝ) := by
        apply sum_congr rfl
        intro j hj
        have h : (j:ℝ) < x-2*δ := Nat.lt_ceil.mp (mem_range.mp hj)
        exact ramp_full hd (by linarith only [h])
      _ = _ := by simp
  have ht : x-2*δ ≤ (r:ℝ) := Nat.le_ceil _
  rw [←he] at ht
  exact ht.trans (sum_le_sum_of_subset_of_nonneg (range_mono hr)
    (fun _ _ _ => (ramp_unit _ _ _).1))

namespace Band

variable {n p i j k a b l L : ℕ} {q E δ τ ρ : ℝ} (D : Band n p q E)

def Q (δ : ℝ) (i j : ℕ) := ramp δ i (D.α j)

theorem Q_unit (δ : ℝ) (i : ℕ) : UnitData (D.Q δ i) := fun _ => ramp_unit _ _ _

theorem Q_total (hd : 0 < δ) (hl : L ≤ n) :
    q*L-E-2*δ*L ≤ ∑ i ∈ range p, seg (D.Q δ i) 0 L := by
  unfold seg Q
  simp only [zero_add]
  rw [sum_comm]
  have hh := sum_le_sum (s:=range L) fun j _ => ramp_layers hd (D.unit j).2
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hh
  linarith only [hh,D.floor L hl]

theorem Q_change (hd : 0 < δ) (hl : L ≤ n) (i : ℕ) :
    (∑ j ∈ range L, |D.Q δ i (j+1)-D.Q δ i j|) ≤ E/δ := by
  have hs := sum_le_sum (s:=range L) fun j _ => ramp_diff hd i (D.α (j+1)) (D.α j)
  simp only [div_eq_mul_inv,←sum_mul] at hs
  rw [div_eq_mul_inv]
  exact hs.trans (mul_le_mul_of_nonneg_right
    ((sum_le_sum_of_subset_of_nonneg (range_mono hl)
      (fun _ _ _ => abs_nonneg _)).trans D.change) (by positivity))

end Band

end Shear

end ReflectedPins
