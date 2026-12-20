import FibreEntropy.Grid

/-!
# A geometric test code for the integer carries

The weight of a signed letter k is r^|k|/(1+2v) with r=v/(1+v).
The finite alphabet retains the zero letter and both signs.
-/

open Real TwoStrips

namespace FibreEntropy
noncomputable section

abbrev Letter (a : ℕ) := Option (Bool × Fin (a+2))
abbrev Transcript (a : ℕ) (B : Sites) := B → Letter a

variable {a P : ℕ} {x y v : ℝ} {B : Sites}

def decodeLetter : Letter a → ℤ
  | none => 0
  | some (s, k) => if s then (k.val : ℤ)+1 else -((k.val : ℤ)+1)

theorem carry_size (P a : ℕ) (x : ℝ) (q : ℕ × ℕ) : (carry P a x q).natAbs ≤ a+2 := by
  obtain ⟨i,j⟩ := q
  have h : |(carry P a x (i,j) : ℝ)| ≤ (a : ℝ)+2 := by
    rw [carry_identity]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, Nat.abs_cast]
    refine (add_le_add (mul_le_mul_of_nonneg_left (abs_centered _) (Nat.cast_nonneg _))
      ((abs_add_le _ _).trans (add_le_add (abs_centered _) (abs_centered _)))).trans ?_
    linarith [Nat.cast_nonneg (α := ℝ) a]
  have h' : ((carry P a x (i,j)).natAbs : ℝ) ≤ (a : ℝ)+2 := by simpa using h
  exact_mod_cast h'

def letter (P a : ℕ) (x : ℝ) (q : ℕ × ℕ) : Letter a :=
  let z := carry P a x q
  if h : z = 0 then none
  else some (decide (0 < z), ⟨z.natAbs-1, by have := carry_size P a x q; omega⟩)

theorem decode_letter (P a : ℕ) (x : ℝ) (q : ℕ × ℕ) :
    decodeLetter (letter P a x q) = carry P a x q := by
  unfold letter
  dsimp only
  split
  · simp_all [decodeLetter]
  · simp only [decodeLetter, decide_eq_true_eq]
    split <;> omega

def report (P a : ℕ) (B : Sites) (x : ℝ) : Transcript a B :=
  fun q => letter P a x q.val

theorem report_same (h : report P a B x = report P a B y) :
    ∀ q ∈ B, carry P a x q = carry P a y q := by
  intro q hq
  rw [← decode_letter, ← decode_letter P a y]
  exact congrArg decodeLetter (congrFun h ⟨q,hq⟩)

def ratioCode (v : ℝ) : ℝ := v/(1+v)
def symbolWeight (v : ℝ) (t : Letter a) : ℝ :=
  ratioCode v ^ (decodeLetter t).natAbs / (1+2*v)

theorem symbol_positive (hv : 0 < v) (t : Letter a) : 0 < symbolWeight v t := by
  unfold symbolWeight ratioCode
  positivity

theorem half_sum (hv : 0 < v) (n : ℕ) :
    (∑ i : Fin n, ratioCode v ^ (i.val+1)) ≤ v := by
  let r := ratioCode v
  have hr : 0 < r := by unfold r ratioCode; positivity
  have he : (1+v)*r = v := mul_div_cancel₀ _ (by positivity)
  have h := geom_sum_mul r n
  have he' : (∑ i ∈ Finset.range n, r ^ i)*r = v * (1-r^n) := by
    linear_combination -v*h + (∑ i ∈ Finset.range n, r ^ i)*he
  rw [Fin.sum_univ_eq_sum_range (fun i => ratioCode v ^ (i+1))]
  simp only [pow_succ, ← Finset.sum_mul]
  exact he'.le.trans (mul_le_of_le_one_right hv.le (sub_le_self _ (by positivity)))

theorem symbol_sum (hv : 0 < v) (a : ℕ) : ∑ t : Letter a, symbolWeight v t ≤ 1 := by
  unfold symbolWeight
  rw [← Finset.sum_div, div_le_iff₀ (by positivity), one_mul,
    Fintype.sum_option, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [decodeLetter, Int.natAbs_zero, pow_zero, if_true, Bool.false_eq_true,
    if_false, Int.natAbs_neg, Int.natAbs_add_of_nonneg (Int.natCast_nonneg _) (show (0 : ℤ) ≤ 1 by decide),
    Int.natAbs_natCast, Int.natAbs_one]
  linarith [half_sum hv (a+2)]

def reportWeight (v : ℝ) (z : Transcript a B) : ℝ :=
  ∏ q : B, symbolWeight v (z q)

theorem report_positive (hv : 0 < v) (z : Transcript a B) : 0 < reportWeight v z :=
  Finset.prod_pos (fun _ _ => symbol_positive hv _)

theorem report_sum (hv : 0 < v) (a : ℕ) (B : Sites) :
    ∑ z : Transcript a B, reportWeight v z ≤ 1 := by
  rw [show (∑ z : Transcript a B, reportWeight v z) =
      ∏ _q : B, ∑ t : Letter a, symbolWeight v t from
      (Fintype.prod_sum (κ := fun _ : B => Letter a) (fun _ t => symbolWeight v t)).symm]
  exact Finset.prod_le_one (fun _ _ => Finset.sum_nonneg fun _ _ => (symbol_positive hv _).le)
    (fun _ _ => symbol_sum hv a)

theorem report_length (hv : 0 < v) (P a : ℕ) (B : Sites) (x : ℝ) :
    -log (reportWeight v (report P a B x)) =
      ∑ q ∈ B, (log (1+2*v) + log ((1+v)/v) * ((carry P a x q).natAbs : ℝ)) := by
  rw [reportWeight, Real.log_prod (fun _ _ => (symbol_positive hv _).ne'),
    ← Finset.sum_neg_distrib, ← Finset.sum_attach B, ← Finset.univ_eq_attach]
  refine Finset.sum_congr rfl fun q _ => ?_
  unfold symbolWeight report
  rw [decode_letter, Real.log_div (by unfold ratioCode; positivity) (by positivity),
    Real.log_pow, ratioCode, Real.log_div hv.ne' (by positivity),
    Real.log_div (by positivity) hv.ne']
  ring

end
end FibreEntropy
