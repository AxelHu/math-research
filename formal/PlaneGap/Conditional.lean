import PlaneGap.Law

/-! Conditioning on a finite event. Cells with zero event mass are allowed. -/

noncomputable section

namespace PlaneGap

open Finset Real

namespace Law

variable {A B : Type*} [Fintype A] (P : Law A) (E : A → Bool)

def weight (a : A) : ℝ := if E a then P.p a else 0

def mass : ℝ := ∑ a, P.weight E a

theorem weight_nonneg (a : A) : 0 ≤ P.weight E a := by
  unfold weight
  split
  · exact P.nonneg a
  · exact le_rfl

theorem weight_le (a : A) : P.weight E a ≤ P.p a := by
  unfold weight
  split
  · exact le_rfl
  · exact P.nonneg a

def given (h : 0 < P.mass E) : Law A where
  p a := P.weight E a / P.mass E
  nonneg a := div_nonneg (P.weight_nonneg E a) h.le
  total := by
    simp only [div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ h.ne'

theorem given_avg (h : 0 < P.mass E) (f : A → ℝ) :
    (P.given E h).avg f = (∑ a, P.weight E a * f a) / P.mass E := by
  unfold avg
  simp only [given, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro a _
  ring

variable [DecidableEq B] (F : View A B)

def cell (i : ℕ) (b : B) : ℝ := ∑ a with F.obs i a = b, P.p a

def hits (i : ℕ) (b : B) : ℝ := ∑ a with F.obs i a = b, P.weight E a

theorem hits_nonneg (i : ℕ) (b : B) : 0 ≤ P.hits E F i b :=
  sum_nonneg fun a _ => P.weight_nonneg E a

theorem hits_le (i : ℕ) (b : B) : P.hits E F i b ≤ P.cell F i b :=
  sum_le_sum fun a _ => P.weight_le E a

theorem hits_anti {i j : ℕ} (hij : i ≤ j) (a : A) :
    P.hits E F j (F.obs j a) ≤ P.hits E F i (F.obs i a) := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro b hb
    exact mem_filter.mpr ⟨mem_univ _, F.refines hij (mem_filter.mp hb).2⟩
  · intro b _ _
    exact P.weight_nonneg E b

/-- Reciprocal of the posterior on cells hit by the event. The value one on other
cells keeps the process positive without changing any conditional expectation. -/
def ratio (i : ℕ) (b : B) : ℝ :=
  if P.hits E F i b = 0 then 1 else P.cell F i b / P.hits E F i b

def inverse (i : ℕ) (a : A) : ℝ := P.ratio E F i (F.obs i a)

theorem inverse_ge (i : ℕ) (a : A) : 1 ≤ P.inverse E F i a := by
  unfold inverse ratio
  split
  · exact le_rfl
  · next hh =>
      exact (one_le_div (lt_of_le_of_ne (P.hits_nonneg E F i _) (Ne.symm hh))).mpr
        (P.hits_le E F i _)

theorem inverse_zero (h : 0 < P.mass E) (a : A) :
    P.inverse E F 0 a = 1 / P.mass E := by
  have hf : (univ.filter fun b => F.obs 0 b = F.obs 0 a) = univ := by
    ext b
    simp [F.initial b a]
  have hh : P.hits E F 0 (F.obs 0 a) = P.mass E := by rw [hits, hf, mass]
  have hc : P.cell F 0 (F.obs 0 a) = 1 := by rw [cell, hf, P.total]
  simp [inverse, ratio, hh, hc, h.ne']

end Law

end PlaneGap
