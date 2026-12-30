import PrimeObstruction.Convolution
import PrimeObstruction.Count

noncomputable section
namespace PrimeObstruction.Series.Word

open Finset Integral
variable {ι : Type*}

variable [DecidableEq ι]

def Below (F : Coeff ι) (n : ℕ) : Prop :=
  ∀ z : List ι, z.length < n → F (delta z) = 0

variable {n m : ℕ} {F G : Coeff ι}

lemma prod_short_right (F : Coeff ι) (hg : Below G m)
    {z : List ι} (hz : z.length < m) : prod F G (delta z) = 0 := by
  induction z generalizing F with
  | nil =>
    rw [delta_nil, prod, show G [] = 0 from hg [] hz, mul_zero]
  | cons x z ih =>
    rw [delta_cons, prod, ih _ (by simp only [List.length_cons] at hz; omega),
      ← delta_cons, hg _ hz, mul_zero, zero_add]

lemma prod_first (hf : Below F n) (hg : Below G m)
    {z : List ι} (hz : z.length ≤ n+m) :
    prod F G (delta z) = F (delta (z.take n)) * G (delta (z.drop n)) := by
  induction n generalizing z F with
  | zero =>
    cases z with
    | nil => rfl
    | cons x z =>
      rw [delta_cons, prod, prod_short_right _ hg (by simp at hz; omega), add_zero]
      rfl
  | succ n ih =>
    have he : F [] = 0 := hf [] (by simp)
    cases z with
    | nil => simp [prod, he]
    | cons x z =>
      rw [delta_cons, prod, he, zero_mul, zero_add, List.take_succ_cons, delta_cons,
        List.drop_succ_cons]
      exact ih (F := fun L => F (basis ℤ x :: L))
        (fun u hu => hf (x::u) (by simp [hu])) (by simp only [List.length_cons] at hz; omega)

lemma prod_below (hf : Below F n) (hg : Below G m) : Below (prod F G) (n+m) := by
  intro z hz
  rw [prod_first hf hg hz.le]
  by_cases h : z.length < n
  · rw [hf (z.take n) (by simp; omega), zero_mul]
  · rw [hg (z.drop n) (by rw [List.length_drop]; omega), mul_zero]

lemma part_below_one (w : Signed ι) : Below (part w) 1 := by
  intro z hz
  have he := List.length_eq_zero_iff.mp (show z.length = 0 by omega)
  rw [he, delta_nil, part_nil]

lemma part_sum (w v : Signed ι) (hw : Below (part w) n)
    {z : List ι} (hz : z.length ≤ n) :
    part (w++v) (delta z) = part w (delta z) + part v (delta z) := by
  rw [part_append, prod_below hw (part_below_one v) z (by omega), add_zero]

lemma part_sum_right (w v : Signed ι) (hv : Below (part v) n)
    {z : List ι} (hz : z.length ≤ n) :
    part (w++v) (delta z) = part w (delta z) + part v (delta z) := by
  rw [part_append, prod_below (part_below_one w) hv z (by omega), add_zero]

end PrimeObstruction.Series.Word
