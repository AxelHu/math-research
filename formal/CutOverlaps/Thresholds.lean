import CutOverlaps.WordCost

/-! The explicit information threshold and the residual word
exception from the tree estimate. No lower bound on atom masses
enters either estimate. -/

noncomputable section
open MeasureTheory Set MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps

def limitBits (m n : ℕ) := (2 + 3 * (Real.log m / Real.log 2)) * n

def wordFloor (m N : ℕ) := Real.exp (-((N:ℝ) * (2 * Real.log 2 + Real.log m)))

theorem limit_nonneg {m : ℕ} (hm : 0 < m) (n : ℕ) : 0 ≤ limitBits m n := by
  have e := Real.log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hm)
  have c := log_two_pos
  unfold limitBits
  positivity

theorem exp_card {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (m:ℝ)^n = Real.exp ((n:ℝ) * Real.log m) := by
  rw [Real.exp_nat_mul,Real.exp_log (by positivity)]

theorem word_decay {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (m:ℝ)^n * Real.exp (-(limitBits m n * Real.log 2)/2) ≤ (1/2:ℝ)^n := by
  have e := Real.log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hm)
  have h := log_two_pos
  have t : (n:ℝ)*Real.log m + -(limitBits m n * Real.log 2)/2 =
      -((n:ℝ) * Real.log 2) - (n:ℝ) * Real.log m / 2 := by
    unfold limitBits
    field_simp
    ring
  rw [exp_card hm,←Real.exp_add,t,one_div,inv_pow]
  have f : (2:ℝ)^n = Real.exp ((n:ℝ)*Real.log 2) := by
    rw [Real.exp_nat_mul,Real.exp_log (by norm_num)]
  rw [f,←Real.exp_neg]
  exact Real.exp_le_exp.mpr (sub_le_self _ (by positivity))

variable {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] (p : Process A)

theorem tail_decay (n : ℕ) :
    (∫ x, spill (information p n) (limitBits (Fintype.card A) n) x ∂p.law) ≤
      2 / Real.log 2 * (1/2:ℝ)^n := by
  refine (word_tail p n _).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (word_decay Fintype.card_pos n)
    (div_nonneg (by norm_num) log_two_pos.le)

def light (b : ℕ) (d : ℝ) : Set (Path A) :=
  prefixEvent (b := b) fun w => wordProb p w < d

omit [Nonempty A] in
theorem light_measurable (b : ℕ) (d : ℝ) : MeasurableSet (light p b d) :=
  prefix_measurable _

omit [Nonempty A] in
theorem light_bound (b : ℕ) {d : ℝ} (hd : 0 ≤ d) :
    p.law.real (light p b d) ≤ (Fintype.card A:ℝ)^b * d := by
  let f := fun w : Word A b => wordProb p w < d
  have eq := p.prefix_sum f MeasurableSet.univ
  simp only [inter_univ] at eq
  unfold light
  rw [←eq]
  calc
    _ ≤ ∑ _ ∈ Finset.univ.filter f, d := Finset.sum_le_sum fun w hw =>
      le_of_lt (show wordProb p w < d from (Finset.mem_filter.mp hw).2)
    _ ≤ ∑ _ : Word A b, d :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => hd)
    _ = _ := by simp [Word]

theorem light_decay {b N : ℕ} (hb : b ≤ N) :
    p.law.real (light p b (wordFloor (Fintype.card A) N)) ≤ (1/4:ℝ)^N := by
  have m : 0 < Fintype.card A := Fintype.card_pos
  have e := Real.log_nonneg (show (1:ℝ) ≤ Fintype.card A by exact_mod_cast m)
  refine (light_bound p b (d := wordFloor (Fintype.card A) N) (Real.exp_pos _).le).trans ?_
  rw [wordFloor,exp_card m,←Real.exp_add]
  calc
    _ ≤ Real.exp (-((N:ℝ) * Real.log 2) + -((N:ℝ) * Real.log 2)) := by
      apply Real.exp_le_exp.mpr
      have a := mul_le_mul_of_nonneg_right (show (b:ℝ) ≤ N by exact_mod_cast hb) e
      linarith
    _ = _ := by
      rw [Real.exp_add,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num),←inv_pow,
        ←mul_pow]
      norm_num

end CutOverlaps
