import PrimeObstruction.Character
import PrimeObstruction.IntegralTests
import PrimeObstruction.Alternative

noncomputable section
namespace PrimeObstruction.Series

open Finset Integral
variable {ι : Type*}

namespace Word

abbrev Tests (ι : Type*) := List (ι → ℤ)
abbrev Coeff (ι : Type*) := Tests ι → ℤ

def series (w : Signed ι) : Coeff ι := fun L => coefficient L w

@[simp] lemma series_nil (w : Signed ι) : series w [] = 1 := rfl

@[simp] lemma series_empty (v : ι → ℤ) (L : Tests ι) : series [] (v::L) = 0 := rfl

lemma quasi_linear (s t : Tests ι) (F G : Coeff ι) (a : ℤ) :
    quasi (fun l => F l + a * G l) s t = quasi F s t + a * quasi G s t := by
  induction s generalizing t F G with
  | nil => simp only [quasi]
  | cons b s ih =>
    induction t generalizing F G with
    | nil => simp only [quasi]
    | cons c t ht =>
      rw [quasi, quasi.eq_3 F, quasi.eq_3 G]
      rw [ih, ht, ih]
      ring

lemma quasi_zero (s t : Tests ι) : quasi (fun _ => (0 : ℤ)) s t = 0 := by
  induction s generalizing t with
  | nil => simp only [quasi]
  | cons b s ih =>
    induction t with
    | nil => simp only [quasi]
    | cons c t ht => rw [quasi, ih, ht, ih]; simp

def Step (F G : Coeff ι) (x : ι) : Prop :=
  ∀ a s, F (a::s) = G (a::s) + a x * G s

def Mult (F : Coeff ι) : Prop := ∀ s t, quasi F s t = F s * F t

lemma step_quasi {F G : Coeff ι} {x : ι} (h : Step F G x)
    (a b : ι → ℤ) (s t : Tests ι) :
    quasi F (a::s) (b::t) =
      quasi G (a::s) (b::t) + a x * quasi G s (b::t) +
      b x * quasi G (a::s) t + a x * b x * quasi G s t := by
  have he (v : ι → ℤ) :
      (fun l => F (v::l)) = fun l => G (v::l) + v x * G l := funext (h v)
  rw [quasi, quasi.eq_3 G, he, he, he, quasi_linear, quasi_linear, quasi_linear,
    Pi.mul_apply]
  ring

lemma step_mult {F G : Coeff ι} {x : ι} (h : Step F G x)
    (hf : F [] = 1) (hg : G [] = 1) : Mult F ↔ Mult G := by
  constructor
  · intro hp s t
    induction s generalizing t with
    | nil => simp only [quasi, hg, one_mul]
    | cons a s ih =>
      induction t with
      | nil => simp only [quasi, hg, mul_one]
      | cons b t ht =>
        have e := hp (a::s) (b::t)
        rw [step_quasi h, ih, ht, ih, h a, h b] at e
        linear_combination e
  · intro hp s t
    cases s with
    | nil => simp only [quasi, hf, one_mul]
    | cons a s =>
      cases t with
      | nil => simp only [quasi, hf, mul_one]
      | cons b t =>
        rw [step_quasi h, hp, hp, hp, hp, h a, h b]
        ring

lemma series_mult (w : Signed ι) : Mult (series w) := by
  induction w with
  | nil =>
    intro s t
    cases s with
    | nil => simp [quasi]
    | cons a s =>
      cases t with
      | nil => simp [quasi]
      | cons b t =>
        rw [quasi]
        simp only [series_empty, quasi_zero, zero_add, mul_zero]
  | cons i w ih =>
    rcases i with ⟨x, b⟩
    cases b
    · have e : Step (series w) (series ((x,false)::w)) x := by
        intro a s
        exact (sub_eq_iff_eq_add.mp (coefficient_backward x w a s).symm)
      exact (step_mult e rfl rfl).mp ih
    · have e : Step (series ((x,true)::w)) (series w) x :=
        coefficient_forward x w
      exact (step_mult e rfl rfl).mpr ih

theorem series_character (c : ℕ) (w : Signed ι) : Character c (series w) where
  unit := rfl
  product := fun s t _ => series_mult w s t
  expand := by
    intro _ _ s t v _
    simpa [series, pull, Function.comp_id, basis] using
      coefficient_split (id : ι → ι) w s v t

end Word
end PrimeObstruction.Series
