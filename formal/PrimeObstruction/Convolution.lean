import PrimeObstruction.Word

noncomputable section
namespace PrimeObstruction.Series.Word

open Finset Integral
variable {ι : Type*}

/-- Ordered prefix/suffix convolution of integral coefficient functions. -/
def prod (F G : Coeff ι) : Coeff ι
  | [] => F [] * G []
  | v::L => F [] * G (v::L) + prod (fun s => F (v::s)) G L

lemma prod_linear (F G J : Coeff ι) (a : ℤ) (L : Tests ι) :
    prod (fun s => F s + a * G s) J L = prod F J L + a * prod G J L := by
  induction L generalizing F G with
  | nil => simp only [prod]; ring
  | cons v L ih =>
    rw [prod, ih, prod.eq_2 F, prod.eq_2 G]
    ring

lemma prod_zero (J : Coeff ι) (L : Tests ι) : prod (fun _ => 0) J L = 0 := by
  induction L with
  | nil => simp [prod]
  | cons v L ih => rw [prod, ih]; simp

lemma prod_left_one (J : Coeff ι) : prod (series []) J = J := by
  funext L
  cases L with
  | nil => simp [prod]
  | cons v L =>
    rw [prod]
    simp only [series_nil, one_mul, series_empty, prod_zero, add_zero]

lemma prod_right_one (J : Coeff ι) : prod J (series []) = J := by
  funext L
  induction L generalizing J with
  | nil => simp [prod]
  | cons v L ih => rw [prod, ih, series_empty, mul_zero, zero_add]

variable {F G F' G' : Coeff ι} {x : ι}

lemma Step.prod (h : Step F G x) (he : F [] = G []) (J : Coeff ι) :
    Step (Word.prod F J) (Word.prod G J) x := by
  intro v L
  have eh : (fun s => F (v::s)) = fun s => G (v::s) + v x * G s :=
    funext (h v)
  rw [Word.prod, Word.prod.eq_2 G J, eh, prod_linear, he, add_assoc]

lemma Step.congr (h : Step F G x) (h' : Step F' G' x)
    (hf : F [] = F' []) (hg : G [] = G' []) : F = F' ↔ G = G' := by
  constructor
  · intro e
    funext L
    induction L with
    | nil => exact hg
    | cons v L ih =>
      have h1 := h v L
      rw [e, h' v, ih] at h1
      exact (add_right_cancel h1).symm
  · intro e
    funext L
    cases L with
    | nil => exact hf
    | cons v L => rw [h v, h' v, e]

lemma forward (x : ι) (w : Signed ι) :
    Step (series ((x,true)::w)) (series w) x := coefficient_forward x w

lemma backward (x : ι) (w : Signed ι) :
    Step (series w) (series ((x,false)::w)) x :=
  fun a s => sub_eq_iff_eq_add.mp (coefficient_backward x w a s).symm

theorem series_append (w w' : Signed ι) :
    series (w ++ w') = prod (series w) (series w') := by
  induction w with
  | nil => rw [List.nil_append, prod_left_one]
  | cons i w ih =>
    rcases i with ⟨x,b⟩
    cases b
    · exact ((backward x (w++w')).congr ((backward x w).prod rfl (series w'))
        (by simp [prod]) (by simp [prod])).mp ih
    · exact ((forward x (w++w')).congr ((forward x w).prod rfl (series w'))
        (by simp [prod]) (by simp [prod])).mpr ih

def part (w : Signed ι) : Coeff ι := fun L => series w L - series [] L

@[simp] lemma part_nil (w : Signed ι) : part w [] = 0 := by simp [part]
@[simp] lemma part_cons (w : Signed ι) (v : ι → ℤ) (L : Tests ι) :
    part w (v::L) = series w (v::L) := by simp [part]

lemma prod_sub (F G J : Coeff ι) (L : Tests ι) :
    prod J (fun s => F s - G s) L = prod J F L - prod J G L := by
  induction L generalizing J with
  | nil => simp only [prod]; ring
  | cons v L ih =>
    rw [prod, ih, prod.eq_2 J F, prod.eq_2 J G]
    ring

theorem part_append (w w' : Signed ι) (L : Tests ι) :
    part (w ++ w') L = part w L + part w' L + prod (part w) (part w') L := by
  unfold part
  have e (s : Tests ι) : series w s - series [] s =
      series w s + (-1) * series [] s := by ring
  simp_rw [e]
  rw [series_append, prod_linear, prod_left_one, prod_sub, prod_right_one]
  ring

end PrimeObstruction.Series.Word
