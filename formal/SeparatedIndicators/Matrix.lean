import SeparatedIndicators.Directional
import Mathlib.Analysis.MeanInequalities

/-!
The finite assignment problem as a family of nonnegative linear maps.
The matrices include the scaling of every destination label. Their
gradients are computed for every real q > 1, including at empty labels.
-/

noncomputable section
namespace SeparatedIndicators
open Finset

variable {ι κ α : Type*} [Fintype ι] [Fintype κ] [Fintype α]
variable {p q P : ℝ}

def row (A : κ → ι → ℝ) (z : ι → ℝ) (j : κ) := ∑ i, A j i*z i

def expense (q : ℝ) (A : κ → ι → ℝ) (z : ι → ℝ) := ∑ j, (row A z j)^q

def gradient (q : ℝ) (A : κ → ι → ℝ) (z : ι → ℝ) (i : ι) :=
  ∑ j, A j i*(row A z j)^(q-1)

def controls (p q P : ℝ) (A : α → κ → ι → ℝ) (c : ι → ℝ) :=
  ∀ z : ι → ℝ, (∀ i, 0 ≤ z i) → ∃ a,
    ∑ i, z i*c i ≤ P^p⁻¹ * (expense q (A a) z)^q⁻¹

omit [Fintype κ] in
theorem row_nonneg {A : κ → ι → ℝ} {z : ι → ℝ} (hA : ∀ j i, 0 ≤ A j i)
    (hz : ∀ i, 0 ≤ z i) (j : κ) : 0 ≤ row A z j :=
  sum_nonneg fun i _ => mul_nonneg (hA j i) (hz i)

theorem expense_nonneg {A : κ → ι → ℝ} {z : ι → ℝ} (hA : ∀ j i, 0 ≤ A j i)
    (hz : ∀ i, 0 ≤ z i) (q : ℝ) : 0 ≤ expense q A z :=
  sum_nonneg fun j _ => Real.rpow_nonneg (row_nonneg hA hz j) _

theorem gradient_dot (A : κ → ι → ℝ) (x v : ι → ℝ) (q : ℝ) :
    ∑ i, v i*gradient q A x i = ∑ j, row A v j*(row A x j)^(q-1) := by
  simp only [gradient,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [show row A v j = ∑ i, A j i*v i from rfl,sum_mul]
  apply sum_congr rfl
  intro i _
  ring

omit [Fintype κ] in
theorem row_line (A : κ → ι → ℝ) (x v : ι → ℝ) (j : κ) (t : ℝ) :
    row A (fun i => x i+t*v i) j = row A x j+t*row A v j := by
  simp only [row,mul_add,sum_add_distrib,mul_sum]
  congr 1
  apply sum_congr rfl
  intro i _
  ring

theorem expense_derivative (hq : 1 < q) (A : κ → ι → ℝ) (x v : ι → ℝ) :
    HasDerivAt (fun t : ℝ => expense q A (fun i => x i+t*v i) / q)
      (∑ i, v i*gradient q A x i) 0 := by
  have hn := zero_lt_one.trans hq
  have h (j : κ) :
      HasDerivAt (fun t : ℝ => (row A x j+t*row A v j)^q / q)
        (row A v j*(row A x j)^(q-1)) 0 := by
    have hg : HasDerivAt (fun t : ℝ => row A x j+t*row A v j) (row A v j) 0 := by
      simpa using ((hasDerivAt_id' (0:ℝ)).mul_const (row A v j)).const_add (row A x j)
    have hl := (hg.rpow_const (Or.inr hq.le)).div_const q
    simp only [zero_mul,add_zero] at hl
    convert hl using 1
    field_simp
  simp only [expense,gradient_dot,row_line,sum_div]
  exact HasDerivAt.fun_sum fun j _ => h j

theorem young_step (hpq : p.HolderConjugate q) (hP : 0 ≤ P) {d L : ℝ} (hd : 0 ≤ d)
    (hl : L ≤ P^p⁻¹*d^q⁻¹) : L ≤ P/p+d/q := by
  have hm := Real.young_inequality_of_nonneg (Real.rpow_nonneg hP p⁻¹)
    (Real.rpow_nonneg hd q⁻¹) hpq
  rw [Real.rpow_inv_rpow hP hpq.ne_zero,Real.rpow_inv_rpow hd hpq.symm.ne_zero] at hm
  exact hl.trans hm

theorem necessary_support (hpq : p.HolderConjugate q) (hP : 0 ≤ P)
    {A : α → κ → ι → ℝ} (hA : ∀ a j i, 0 ≤ A a j i)
    {c x : ι → ℝ} (hx : ∀ i, 0 ≤ x i) (hl : ∑ i, x i*c i = P)
    (hb : ∀ a, expense q (A a) x ≤ P) (hu : controls p q P A c) :
    ∃ (δ : Type) (_ : Fintype δ) (π : δ → ℝ) (a : δ → α),
      (∀ j, 0 ≤ π j) ∧ ∑ j, π j = 1 ∧ (∀ j, expense q (A (a j)) x = P) ∧
      ∀ i, c i ≤ ∑ j, π j*gradient q (A (a j)) x i := by
  have hm (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (t : ℝ) (ht : 0 < t) :
      ∃ a, P/q+t*(∑ i, v i*c i) ≤ expense q (A a) (fun i => x i+t*v i)/q := by
    have hz (i) : 0 ≤ x i+t*v i := add_nonneg (hx i) (mul_nonneg ht.le (hv i))
    obtain ⟨a,ha⟩ := hu _ hz
    have he := young_step hpq hP (expense_nonneg (hA a) hz q) ha
    have ht' : ∑ i, (x i+t*v i)*c i = P+t*∑ i, v i*c i := by
      simp only [add_mul,sum_add_distrib,hl,mul_sum,mul_assoc]
    rw [ht'] at he
    have hsplit : P/p+P/q=P := by
      rw [div_eq_mul_inv,div_eq_mul_inv,← mul_add,hpq.inv_add_inv_eq_one,mul_one]
    exact ⟨a,by linarith only [he,hsplit]⟩
  obtain ⟨δ,inst,π,a,hπ,hp,ht,hg⟩ := active_support
    (C := fun a z => expense q (A a) z/q) (g := fun a => gradient q (A a) x)
    (fun a => div_le_div_of_nonneg_right (hb a) hpq.symm.nonneg)
    (fun v _ a => expense_derivative hpq.symm.lt (A a) x v) hm
  exact ⟨δ,inst,π,a,hπ,hp,fun j => (div_left_inj' hpq.symm.ne_zero).mp (ht j),hg⟩

end SeparatedIndicators
