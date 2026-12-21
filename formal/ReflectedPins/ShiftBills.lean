import ReflectedPins.Bills

/-! The variation of the original incoming data absorbs a deterministic lag in the reversed test. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

namespace Shear

namespace Band

variable {n p i j u k N K v : ℕ} {q E δ ε T : ℝ} (D : Band n p q E)

def lag (u s : ℕ) := ∑ j ∈ range (u+1), D.P (s+j)*D.loss u j

theorem loss_step (hj : j < u) :
    D.loss u j ≤ D.loss u (j+1)+|D.α (u-(j+1)+1)-D.α (u-(j+1))| := by
  have he : u-(j+1)+1 = u-j := by omega
  rw [he]
  apply max_le
  · have hh : D.α (u-(j+1))-D.c u ≤ D.loss u (j+1) := le_max_left _ _
    linarith only [hh,le_abs_self (D.α (u-j)-D.α (u-(j+1)))]
  · exact add_nonneg (D.loss_nn _ _) (abs_nonneg _)

theorem lag_step (hu : u < n) (s : ℕ) :
    D.lag u (s+1) ≤ D.lag u s + E + p := by
  have hh := sum_le_sum (s:=range u) fun j hj => show
      D.P (s+1+j)*D.loss u j ≤ D.P (s+(j+1))*D.loss u (j+1)+
        |D.α (u-(j+1)+1)-D.α (u-(j+1))| by
    rw [show s+1+j=s+(j+1) by omega]
    apply le_trans (mul_le_mul_of_nonneg_left (D.loss_step (mem_range.mp hj)) (D.activity _).1)
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) (D.activity _).2)
  rw [sum_add_distrib] at hh
  have hv : (∑ j ∈ range u, |D.α (u-(j+1)+1)-D.α (u-(j+1))|) ≤ E := by
    apply le_trans _ D.change
    apply inject_sum (fun j => u-(j+1)) (fun i => |D.α (i+1)-D.α i|) (fun _ _ => abs_nonneg _)
    · intro i _
      apply mem_range.mpr
      omega
    · intro i hi j hj he
      have := mem_range.mp hi
      have := mem_range.mp hj
      dsimp only at he
      omega
  have ht := (mul_le_of_le_one_left (D.loss_nn u u) (D.activity (s+1+u)).2).trans
    (D.loss_le u u)
  have hn := mul_nonneg (D.activity (s+0)).1 (D.loss_nn u 0)
  unfold lag
  rw [sum_range_succ,sum_range_succ' (fun j => D.P (s+j)*D.loss u j)]
  linarith only [hh,hv,ht,hn]

theorem lag_le (hu : u < n) (s : ℕ) :
    D.lag u s ≤ D.line u+s*(E+p) := by
  induction s with
  | zero => simp [lag,line]
  | succ s ih =>
    rw [Nat.cast_succ]
    linarith only [D.lag_step hu s,ih]

theorem smoothed_line (hK : 0 < K) (hu : u < n) :
    (∑ j ∈ range (u+1), smooth D.P K j*D.loss u j) ≤ D.line u+K*(E+p) := by
  have he : (∑ j ∈ range (u+1), smooth D.P K j*D.loss u j)*K =
      ∑ s ∈ range K, D.lag u s := by
    unfold lag
    rw [sum_comm,sum_mul]
    apply sum_congr rfl
    intro j _
    rw [←sum_mul,mul_right_comm,show smooth D.P K j * K=seg D.P j K from
      mean_scale _ _ hK]
    unfold seg
    simp only [Nat.add_comm j]
  apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hK : 0 < (K:ℝ))
  rw [he]
  have hh := sum_le_sum (s:=range K) fun j hj =>
    (D.lag_le hu j).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (mem_range.mp hj).le)
      (add_nonneg D.pay_pos.le (Nat.cast_nonneg (α:=ℝ) p))))
  rw [sum_const,card_range,nsmul_eq_mul,mul_comm (K:ℝ)] at hh
  exact hh

end Band

end Shear

end ReflectedPins
