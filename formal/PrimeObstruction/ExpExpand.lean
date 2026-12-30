import PrimeObstruction.ExpProduct

/-! # Multilinearity on the integer test alphabet -/

noncomputable section
namespace PrimeObstruction.Series.Exp

open Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def basis (i : ι) : ι → ℤ := fun j => if j = i then 1 else 0

/-- Expanding a single slot into the coordinate tests. -/
def Expands (P : Coeff ι) : Prop :=
  ∀ (s t : Tests ι) (v : ι → ℤ), P (s ++ v::t) =
    ∑ i, (v i : ℚ) * P (s ++ basis i::t)

lemma unit_expands : Expands (unit : Coeff ι) := by
  intro s t v
  cases s <;> simp [unit]

lemma letterLog_expands (i : ι) : Expands (letterLog i) := by
  intro s t v
  simp [log_formula, monomial_append, basis, mul_ite, ite_mul]
  ring

variable {P Q : Coeff ι}

lemma Expands.scale (h : Expands P) (q : ℚ) : Expands (fun l => q * P l) := by
  intro s t v
  simp only [h s t v, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  ring

lemma Expands.sum {α : Type*} {a : Finset α} {T : α → Coeff ι}
    (h : ∀ i ∈ a, Expands (T i)) : Expands (fun l => ∑ i ∈ a, T i l) := by
  intro s t v
  simp only [mul_sum]
  rw [sum_comm (s := univ)]
  exact sum_congr rfl fun i hi => h i hi s t v

lemma logarithm_expands (c : ℕ) (r : ι → ℤ) : Expands (logarithm c r) := by
  unfold logarithm
  apply Expands.sum
  intro i _
  exact (letterLog_expands i).scale _

omit [Fintype ι] [DecidableEq ι] in
lemma conv_cons (P Q : Coeff ι) (x : ι → ℤ) (s : Tests ι) :
    conv P Q (x::s) = P [] * Q (x::s) + conv (head P x) Q s := by
  exact congrFun (head_conv P Q x) s

lemma Expands.head_conv_left (h : Expands P) (Q : Coeff ι) (v : ι → ℤ)
    (t : Tests ι) :
    conv (head P v) Q t = ∑ i, (v i : ℚ) * conv (head P (basis i)) Q t := by
  have e (l : Tests ι) : head P v l = ∑ i, (v i : ℚ) * head P (basis i) l :=
    h [] l v
  simp only [conv, e, sum_mul, mul_assoc, cut_sum, cut_scale]

lemma Expands.convolution (hp : Expands P) (hq : Expands Q) : Expands (conv P Q) := by
  intro s t v
  induction s generalizing P with
  | nil =>
    simp only [List.nil_append, conv_cons, mul_add, sum_add_distrib]
    rw [hp.head_conv_left, add_left_inj]
    have h : Q (v::t) = ∑ i, (v i : ℚ) * Q (basis i::t) := hq [] t v
    rw [h, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring
  | cons x s ih =>
    have hp' : Expands (head P x) := fun a b w => hp (x::a) b w
    simp only [List.cons_append, conv_cons, mul_add, sum_add_distrib]
    rw [ih hp', add_left_inj]
    have h : Q (x::(s ++ v::t)) =
        ∑ i, (v i : ℚ) * Q (x::(s ++ basis i::t)) := hq (x::s) t v
    rw [h, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring

lemma Expands.term (h : Expands P) (n : ℕ) : Expands (term P n) := by
  induction n with
  | zero => exact unit_expands
  | succ n ih => exact (h.convolution ih).scale _

lemma Expands.truncated (h : Expands P) (c : ℕ) : Expands (total P c) := by
  unfold total
  exact Expands.sum (fun n _ => h.term n)

end PrimeObstruction.Series.Exp
