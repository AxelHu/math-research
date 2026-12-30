import PrimeObstruction.ExpBeta

/-! # Primitivity of the one-letter logarithm and its balanced sums -/

noncomputable section
namespace PrimeObstruction.Series.Exp

open Finset
variable {ι : Type*}

/-- Product of the given test values at one fixed row. -/
def monomial (i : ι) (l : Tests ι) : ℤ := (l.map (fun v => v i)).prod

@[simp] lemma monomial_nil (i : ι) : monomial i [] = 1 := rfl

@[simp] lemma monomial_cons (i : ι) (x : ι → ℤ) (s : Tests ι) :
    monomial i (x::s) = x i * monomial i s := rfl

lemma monomial_append (i : ι) (s t : Tests ι) :
    monomial i (s++t) = monomial i s * monomial i t := by simp [monomial]

def shifted (i : ι) (k : ℕ) : Coeff ι :=
  fun l => (-1 : ℚ)^(k + l.length) / (k+l.length+1 : ℕ) * monomial i l

lemma shifted_head (i : ι) (k : ℕ) (x : ι → ℤ) :
    head (shifted i k) x = fun s => (x i : ℚ) * shifted i (k+1) s := by
  funext s
  simp only [head, shifted, List.length_cons, monomial_cons, Int.cast_mul,
    Nat.succ_add, Nat.add_succ]
  ring

lemma shifted_mix (i : ι) (k : ℕ) (s t : Tests ι) :
    mix (shifted i k) s t = beta k s.length t.length * monomial i s * monomial i t := by
  induction s generalizing k t with
  | nil => simp [shifted, beta_symm k 0, beta_zero]
  | cons x s ih =>
    induction t generalizing k with
    | nil => simp [shifted, beta_zero]
    | cons y t ht =>
      rw [mix_cons_cons, shifted_head, shifted_head, shifted_head, mix_scale, mix_scale,
        mix_scale, ih, ht, ih]
      simp only [List.length_cons, monomial_cons, Pi.mul_apply, Int.cast_mul]
      rw [beta_step]
      ring

def letterLog (i : ι) : Coeff ι
  | [] => 0
  | x::l => (x i : ℚ) * shifted i 0 l

lemma log_formula (i : ι) (l : Tests ι) :
    letterLog i l = (-1 : ℚ)^(l.length-1) / l.length * monomial i l := by
  cases l with
  | nil => simp [letterLog]
  | cons x l =>
    simp only [letterLog, shifted, List.length_cons, Nat.succ_sub_one, Nat.zero_add,
      monomial_cons, Int.cast_mul]
    ring

def Primitive (P : Coeff ι) : Prop :=
  ∀ s t, mix P s t = P s * unit t + unit s * P t

lemma letterLog_primitive (i : ι) : Primitive (letterLog i) := by
  intro s t
  cases s with
  | nil => simp [letterLog, unit]
  | cons x s =>
    cases t with
    | nil => simp [letterLog, unit]
    | cons y t =>
      have h (v : ι → ℤ) : head (letterLog i) v =
          fun l => (v i : ℚ) * shifted i 0 l := rfl
      rw [mix_cons_cons, h, h, h, mix_scale, mix_scale, mix_scale,
        shifted_mix, shifted_mix, shifted_mix]
      simp only [List.length_cons, monomial_cons, Pi.mul_apply, Int.cast_mul,
        unit, mul_zero, zero_mul, add_zero]
      linear_combination (x i : ℚ) * (y i : ℚ) *
        (monomial i s : ℚ) * (monomial i t : ℚ) * beta_initial s.length t.length

variable [Fintype ι]

def moment (r : ι → ℤ) (l : Tests ι) : ℤ := ∑ i, r i * monomial i l

/-- The primitive series multiplied by the universal denominator. -/
def logarithm (c : ℕ) (r : ι → ℤ) : Coeff ι :=
  fun l => ∑ i, ((multiplier c : ℚ) * r i) * letterLog i l

lemma logarithm_primitive (c : ℕ) (r : ι → ℤ) : Primitive (logarithm c r) := by
  intro s t
  unfold logarithm
  rw [mix_sum, sum_mul, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [mix_scale, letterLog_primitive i]
  ring

lemma logarithm_formula (c : ℕ) (r : ι → ℤ) (l : Tests ι) :
    logarithm c r l = (multiplier c : ℚ) *
      ((-1 : ℚ)^(l.length-1) * moment r l) / l.length := by
  simp only [logarithm, moment, log_formula, Int.cast_sum, Int.cast_mul, mul_sum, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  ring

@[simp] lemma logarithm_nil (c : ℕ) (r : ι → ℤ) : logarithm c r [] = 0 := by
  simp [logarithm_formula]

lemma logarithm_balanced {Q : Type*} (c : ℕ) {r : ι → ℤ}
    {π : ι → Q} (h : Balanced r π) (l : Tests Q) :
    logarithm c r (l.map (fun v => v ∘ π)) = 0 := by
  have he : moment r (l.map (fun v => v ∘ π)) = 0 := by
    simpa [moment, monomial, Function.comp_def] using (h (fun j => monomial j l))
  simp [logarithm_formula, he]

end PrimeObstruction.Series.Exp
