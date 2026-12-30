import PrimeObstruction.ExpCuts

/-! # The quasi-shuffle coproduct preserves concatenation -/

noncomputable section
namespace PrimeObstruction.Series.Exp

open Finset
variable {ι : Type*}

def head (P : Coeff ι) (x : ι → ℤ) : Coeff ι := fun s => P (x::s)

/-- The same quasi-shuffle as in Character, with rational coefficients. -/
def mix (P : Coeff ι) : Kernel ι
  | [], t => P t
  | x::s, [] => P (x::s)
  | x::s, y::t =>
      mix (head P x) s (y::t) + mix (head P y) (x::s) t + mix (head P (x*y)) s t
termination_by s t => s.length + t.length

@[simp] lemma mix_nil_left (P : Coeff ι) (t : Tests ι) : mix P [] t = P t := by rw [mix]

@[simp] lemma mix_nil_right (P : Coeff ι) (s : Tests ι) : mix P s [] = P s := by
  cases s <;> rw [mix]

lemma mix_cons_cons (P : Coeff ι) (x y : ι → ℤ) (s t : Tests ι) :
    mix P (x::s) (y::t) = mix (head P x) s (y::t) +
      mix (head P y) (x::s) t + mix (head P (x*y)) s t := by rw [mix]

lemma mix_cast {F : Tests ι → ℤ} {P : Coeff ι} {c : ℕ}
    (h : ∀ l : Tests ι, l.length ≤ c → (F l : ℚ) = P l)
    (s t : Tests ι) (hc : s.length+t.length ≤ c) :
    ((quasi F s t : ℤ) : ℚ) = mix P s t := by
  induction s generalizing F P c t with
  | nil => rw [quasi, mix_nil_left]; exact h _ (by simpa using hc)
  | cons x s ih =>
    induction t generalizing F P c with
    | nil => rw [quasi, mix_nil_right]; exact h _ (by simpa using hc)
    | cons y t ht =>
      simp only [List.length_cons] at hc
      have hh (z : ι → ℤ) (l : Tests ι) (hl : l.length ≤ c-1) :
          (F (z::l) : ℚ) = head P z l := h _ (by simp; omega)
      rw [quasi, mix, Int.cast_add, Int.cast_add,
        ih (hh x) (y::t) (by simp; omega), ht (hh y) (by simp; omega),
        ih (hh (x*y)) t (by omega)]

lemma mix_add (P Q : Coeff ι) (s t : Tests ι) :
    mix (fun l => P l + Q l) s t = mix P s t + mix Q s t := by
  induction s generalizing P Q t with
  | nil => simp
  | cons x s ih =>
    induction t generalizing P Q with
    | nil => simp
    | cons y t ht =>
      rw [mix_cons_cons, mix_cons_cons P, mix_cons_cons Q]
      unfold head
      rw [ih, ht, ih]
      ring

lemma mix_scale (q : ℚ) (P : Coeff ι) (s t : Tests ι) :
    mix (fun l => q * P l) s t = q * mix P s t := by
  induction s generalizing P t with
  | nil => simp
  | cons x s ih =>
    induction t generalizing P with
    | nil => simp
    | cons y t ht =>
      rw [mix_cons_cons, mix_cons_cons P]
      unfold head
      rw [ih, ht, ih]
      ring

@[simp] lemma mix_zero (s t : Tests ι) : mix (fun _ => 0) s t = 0 := by
  simpa using mix_scale 0 (fun _ => 1) s t

lemma mix_sum {α : Type*} (a : Finset α) (P : α → Coeff ι) (s t : Tests ι) :
    mix (fun l => ∑ i ∈ a, P i l) s t = ∑ i ∈ a, mix (P i) s t := by
  classical
  induction a using Finset.induction_on with
  | empty => simp
  | @insert i a hi ih =>
    simp only [sum_insert hi]
    rw [mix_add, ih]

lemma mix_unit (s t : Tests ι) : mix unit s t = unit s * unit t := by
  cases s with
  | nil => simp [unit]
  | cons x s =>
    cases t with
    | nil => simp [unit]
    | cons y t =>
      rw [mix]
      unfold head
      simp [unit]

lemma head_conv (P Q : Coeff ι) (x : ι → ℤ) :
    head (conv P Q) x =
      fun l => P [] * head Q x l + conv (head P x) Q l := by
  funext s
  rw [head, conv, cut_cons]
  rfl

lemma mix_conv (P Q : Coeff ι) (s t : Tests ι) :
    mix (conv P Q) s t = grid (mix P) (mix Q) s t := by
  induction s generalizing P t with
  | nil => simp [grid, conv]
  | cons x s ih =>
    induction t generalizing P with
    | nil => simp [grid, conv]
    | cons y t ht =>
      rw [mix, head_conv, head_conv, head_conv, mix_add, mix_add, mix_add,
        mix_scale, mix_scale, mix_scale, ih, ht, ih]
      rw [grid_cons_right, grid_cons_left, grid_cons_cons]
      have e : (fun l i => mix P (x::l) (y::i)) =
          fun l i => mix (head P x) l (y::i) +
            mix (head P y) (x::l) i + mix (head P (x*y)) l i := by
        funext l i
        rw [mix]
      rw [e, grid_add, grid_add, mix_cons_cons Q (x:=x) (y:=y) s t]
      simp only [mix_nil_left, mix_nil_right, head]
      ring

end PrimeObstruction.Series.Exp
