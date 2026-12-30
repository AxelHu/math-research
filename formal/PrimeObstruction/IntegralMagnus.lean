import PrimeObstruction.IntegralAffine

/-! # Ordered Magnus coefficients

A test list [f₁,...,fₙ] pairs the tensor of degree n with these linear
functionals in order. At a positive first letter i, take no letter or
take i once. At a negative letter use (1+Xᵢ)⁻¹ = 1 − Xᵢ(1+Xᵢ)⁻¹.
-/

noncomputable section
namespace PrimeObstruction.Integral

variable {R : Type*} [CommRing R] {ι : Type*} {Q : Type*}

private def takeFirst (V : ι → R) (F : Signed ι → R) : Signed ι → R
  | [] => 0
  | (i,true)::w => takeFirst V F w + V i * F w
  | (i,false)::w => takeFirst V F w - V i * F ((i,false)::w)

def coefficient : List (ι → R) → Signed ι → R
  | [] => fun _ => 1
  | V::L => takeFirst V (coefficient L)

lemma coefficient_forward (i : ι) (w : Signed ι) (V : ι → R)
    (L : List (ι → R)) :
    coefficient (V::L) ((i,true)::w) =
      coefficient (V::L) w + V i * coefficient L w := by
  rw [coefficient, takeFirst]

lemma coefficient_backward (i : ι) (w : Signed ι) (V : ι → R)
    (L : List (ι → R)) :
    coefficient (V::L) ((i,false)::w) =
      coefficient (V::L) w - V i * coefficient L ((i,false)::w) := by
  rw [coefficient, takeFirst]

lemma coefficient_power (Z : ι → R) (w : Signed ι) (n : ℕ) :
    coefficient (List.replicate n Z) w = scalar Z w n := by
  induction w generalizing n with
  | nil =>
    cases n <;> simp [coefficient, takeFirst, scalar, unitSeries, List.replicate_succ]
  | cons i w ih =>
    rcases i with ⟨i,b⟩
    induction n with
    | zero => simp [coefficient, scalar_zero]
    | succ n hn =>
      cases b
      · rw [List.replicate_succ, coefficient_backward, hn, ← List.replicate_succ, ih]
        rfl
      · rw [List.replicate_succ, coefficient_forward, ih, ← List.replicate_succ, ih]
        rfl

/-- Sum over replacement of one of n copies of Z by V. -/
def varied (Z V : ι → R) : ℕ → (List (ι → R) → R) → R
  | 0, _ => 0
  | n+1, f => f (V :: List.replicate n Z) + varied Z V n (fun l => f (Z::l))

lemma varied_add (Z V : ι → R) (n : ℕ)
    (f g : List (ι → R) → R) :
    varied Z V n (fun l => f l + g l) = varied Z V n f + varied Z V n g := by
  induction n generalizing f g with
  | zero => simp [varied]
  | succ n ih => rw [varied, ih, varied, varied]; ring

lemma varied_sub (Z V : ι → R) (n : ℕ)
    (f g : List (ι → R) → R) :
    varied Z V n (fun l => f l - g l) = varied Z V n f - varied Z V n g := by
  induction n generalizing f g with
  | zero => simp [varied]
  | succ n ih => rw [varied, ih, varied, varied]; ring

lemma varied_mul (Z V : ι → R) (n : ℕ) (c : R)
    (f : List (ι → R) → R) :
    varied Z V n (fun l => c * f l) = c * varied Z V n f := by
  induction n generalizing f with
  | zero => simp [varied]
  | succ n ih => rw [varied, ih, varied]; ring

lemma varied_const_zero (Z V : ι → R) (n : ℕ) :
    varied Z V n (fun _ => 0) = 0 := by
  induction n <;> simp [varied, *]

lemma grad_varied (Z V : ι → R) (w : Signed ι) (n : ℕ) :
    varied Z V n (fun l => coefficient l w) = grad Z w V n := by
  induction w generalizing n with
  | nil =>
    cases n with
    | zero => rfl
    | succ n => simp [varied, coefficient, takeFirst, varied_const_zero, grad, score]
  | cons i w ih =>
    rcases i with ⟨i,b⟩
    induction n with
    | zero => rfl
    | succ n hn =>
      have h := ih (n+1)
      rw [varied] at h ⊢
      cases b
      · simp only [coefficient_backward, coefficient_power, varied_sub, varied_mul, hn]
        linear_combination h + grad_backward Z w V i n
      · simp only [coefficient_forward, coefficient_power, varied_add, varied_mul, ih]
        linear_combination h - grad_forward Z w V i n

theorem polar_varied (Z Y V : ι → R) (w : Signed ι) (n : ℕ) :
    varied Z V n (fun l => coefficient (Y::l) w) = polar n Z Y V w := by
  induction w with
  | nil => simp [coefficient, takeFirst, varied_const_zero, polar]
  | cons i w ih =>
    rcases i with ⟨i,b⟩
    cases b
    · simp only [coefficient_backward, varied_sub, varied_mul, ih, grad_varied, polar]
    · simp only [coefficient_forward, varied_add, varied_mul, ih, grad_varied, polar]


lemma upper_coefficient (Z Y : ι → R) (n : ℕ) (l : Signed ι) :
    upper n Z Y l = coefficient (Y::List.replicate n Z) l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rcases i with ⟨i,b⟩
    cases b
    · rw [upper, ih, coefficient_backward, coefficient_power]
    · rw [upper, ih, coefficient_forward, coefficient_power]

section Maps

variable {S : Type*} [CommRing S] (r : R →+* S)

lemma map_coefficient (L : List (ι → R)) (l : Signed ι) :
    r (coefficient L l) = coefficient (L.map (fun f => r ∘ f)) l := by
  induction l generalizing L with
  | nil =>
    cases L <;> simp [coefficient, takeFirst]
  | cons i l ih =>
    rcases i with ⟨i,b⟩
    induction L with
    | nil => simp [coefficient]
    | cons f L hn =>
      cases b
      · rw [coefficient_backward, List.map_cons, coefficient_backward, map_sub,
          map_mul, ih, hn]; rfl
      · rw [coefficient_forward, List.map_cons, coefficient_forward, map_add,
          map_mul, ih, ih]; rfl

lemma map_upper (Z Y : ι → R) (n : ℕ) (l : Signed ι) :
    r (upper n Z Y l) = upper n (r ∘ Z) (r ∘ Y) l := by
  rw [upper_coefficient, map_coefficient, upper_coefficient, List.map_cons, List.map_replicate]

lemma map_varied (Z V : ι → R) (n : ℕ)
    (f : List (ι → R) → R) (g : List (ι → S) → S)
    (h : ∀ L, r (f L) = g (L.map (fun y => r ∘ y))) :
    r (varied Z V n f) = varied (r ∘ Z) (r ∘ V) n g := by
  induction n generalizing f g with
  | zero => simp [varied]
  | succ n ih =>
    rw [varied, varied, map_add, h, List.map_cons, List.map_replicate]
    congr 1
    apply ih
    intro L
    exact h (Z::L)

lemma map_polar (Z Y V : ι → R) (n : ℕ) (l : Signed ι) :
    r (polar n Z Y V l) = polar n (r ∘ Z) (r ∘ Y) (r ∘ V) l := by
  rw [← polar_varied, ← polar_varied]
  apply map_varied
  intro L
  exact map_coefficient r (Y::L) l

lemma map_area (Z Y V : ι → R) (n : ℕ) (l : Signed ι) :
    r (area n Z Y V l) = area n (r ∘ Z) (r ∘ Y) (r ∘ V) l := by
  rw [area, map_sub, map_polar, map_polar]
  rfl

end Maps

end PrimeObstruction.Integral
