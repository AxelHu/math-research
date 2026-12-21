import CutOverlaps.WaveBounds

/-! A telescoping estimate for one row of the Gaussian kernel.
Multiplication by the standard deviation includes the zero case. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace CutOverlaps.Dictionary.Packet

def heat (s x : ℝ) := Real.exp (-((s/2)*x)^2)

theorem heat_neg (s x : ℝ) : heat s (-x) = heat s x := by
  simp only [heat,mul_neg,neg_sq]

theorem heat_one (s x : ℝ) : heat s x ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))

def tail (s : ℝ) (n : ℕ) := 4 / (1 + (s/2)*n)

theorem heat_step {s : ℝ} (hs : 0 ≤ s) (n : ℕ) :
    s * heat s (n+1) ≤ tail s n - tail s (n+1) := by
  set y := (s / 2) * (n+1 : ℝ)
  have h₁ : 0 < 1+(s/2)*(n : ℝ) := by positivity
  have h₂ : 0 < 1+y := by positivity
  have b : (1+(s/2)*(n : ℝ))*(1+y) ≤ 2*(1+y^2) := by
    have h : 1+(s/2)*(n : ℝ) ≤ 1+y := by unfold y; linarith
    nlinarith [mul_le_mul_of_nonneg_right h h₂.le, sq_nonneg (1-y)]
  have hex : heat s (n+1) ≤ 1/(1+y^2) := by
    rw [heat,Real.exp_neg,←one_div]
    exact one_div_le_one_div_of_le (by positivity) (by
      unfold y
      linarith [Real.add_one_le_exp (((s/2)*((n:ℝ)+1))^2)])
  calc
    _ ≤ s*(1/(1+y^2)) := mul_le_mul_of_nonneg_left hex hs
    _ ≤ 2*s/((1+(s/2)*(n : ℝ))*(1+y)) := by
      rw [←mul_div_assoc,mul_one]
      exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr
        (by nlinarith [mul_le_mul_of_nonneg_left b hs])
    _ = _ := by
      unfold tail
      rw [Nat.cast_add,Nat.cast_one,←show y = (s/2)*((n:ℝ)+1) from rfl]
      field_simp
      unfold y
      ring

theorem sum_heat_edge {s : ℝ} (hs : 0 ≤ s) (a : ℕ) :
    s * ∑ n ∈ range a, heat s (n+1) ≤ 4 := by
  rw [mul_sum]
  calc
    _ ≤ ∑ n ∈ range a, (tail s n - tail s (n+1)) :=
      sum_le_sum fun n _ => heat_step hs n
    _ = tail s 0 - tail s a := by
      induction a with
      | zero => simp
      | succ a ih => rw [sum_range_succ,ih]; ring
    _ ≤ 4 := by
      have hh : 0 ≤ tail s a := by unfold tail; positivity
      simpa [tail] using sub_le_self (tail s 0) hh

theorem heat_split {s : ℝ} {M : ℕ} (a : Fin M) :
    ∑ b : Fin M, heat s ((a.val:ℝ)-b.val) =
      (∑ n ∈ range a.val, heat s (n+1)) + (∑ n ∈ range (M-a.val-1), heat s (n+1)) + 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun b : ℕ => heat s ((a.val:ℝ)-b)) M]
  have ha := a.isLt
  set n := M-a.val-1
  have hM : M = a.val+(n+1) := by omega
  conv_lhs => arg 1; arg 1; rw [hM]
  rw [sum_range_add,sum_range_succ',←sum_range_reflect
    (fun b : ℕ => heat s ((a.val:ℝ)-b)) a.val]
  have h₁ : (∑ b ∈ range a.val, heat s ((a.val:ℝ)-(a.val-1-b:ℕ))) =
      ∑ b ∈ range a.val, heat s (b+1) := by
    refine sum_congr rfl fun b hb => ?_
    have bl := mem_range.mp hb
    have h : a.val = a.val-1-b+(b+1) := by omega
    have hr := congrArg (Nat.cast (R := ℝ)) h
    push_cast at hr
    congr 1
    linarith
  have h₂ : (∑ b ∈ range n, heat s ((a.val:ℝ)-(a.val+(b+1):ℕ))) =
      ∑ b ∈ range n, heat s (b+1) := by
    refine sum_congr rfl fun b _ => ?_
    rw [←heat_neg s ((b:ℝ)+1)]
    push_cast
    congr 1
    ring
  rw [h₁,h₂,Nat.add_zero,sub_self,show heat s 0 = 1 by norm_num [heat]]
  ring

theorem row_bound {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ 2) {M : ℕ} (a : Fin M) :
    (∑ b : Fin M, heat s ((a.val:ℝ)-b.val))*(1+M*s) ≤ 11*M := by
  have bound : (∑ b : Fin M, heat s ((a.val:ℝ)-b.val)) ≤ M := by
    simpa using sum_le_sum (s := univ) (fun b _ =>
      heat_one s ((a.val:ℝ)-(b : Fin M).val))
  have lim : s*(∑ b : Fin M, heat s ((a.val:ℝ)-b.val)) ≤ 10 := by
    rw [heat_split a]
    linarith [sum_heat_edge hs a.val,sum_heat_edge hs (M-a.val-1)]
  linarith [mul_le_mul_of_nonneg_left lim (Nat.cast_nonneg M)]

def gaussian (M : ℕ) (s : ℝ) := ∑ a : Fin M, ∑ b : Fin M, heat s ((a.val:ℝ)-b.val)

theorem gaussian_bound {s : ℝ} (hs : 0 ≤ s) (hh : s ≤ 2) (M : ℕ) :
    gaussian M s * (1+M*s) ≤ 11*(M:ℝ)^2 := by
  rw [gaussian,sum_mul]
  refine (sum_le_sum fun a _ => row_bound hs hh a).trans_eq ?_
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

end CutOverlaps.Dictionary.Packet
