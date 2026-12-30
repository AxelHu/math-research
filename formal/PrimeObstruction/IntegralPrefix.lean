import PrimeObstruction.Signed

/-! # Scalar prefixes for a signed word

We read a list from its tail to its head. A positive step multiplies the scalar
series by 1+tX. A negative step divides by the same linear factor. -/

noncomputable section
namespace PrimeObstruction.Integral

open Finset
variable {R : Type*} [CommRing R] {ι : Type*}

abbrev Series (R : Type*) := ℕ → R

def unitSeries (R : Type*) [CommRing R] : Series R := fun n => if n = 0 then 1 else 0

def forward (t : R) (f : Series R) : Series R
  | 0 => f 0
  | n+1 => f (n+1) + t * f n

def backward (t : R) (f : Series R) : Series R
  | 0 => f 0
  | n+1 => f (n+1) - t * backward t f n

@[simp] lemma forward_backward (t : R) (f : Series R) :
    forward t (backward t f) = f := by
  ext n
  cases n <;> simp [forward, backward]

@[simp] lemma backward_forward (t : R) (f : Series R) :
    backward t (forward t f) = f := by
  funext n
  induction n with
  | zero => rfl
  | succ n ih => rw [backward, ih, forward, add_sub_cancel_right]

lemma forward_comm (t u : R) (f : Series R) :
    forward t (forward u f) = forward u (forward t f) := by
  funext n
  cases n with
  | zero => rfl
  | succ n =>
    cases n <;> simp only [forward] <;> ring

lemma backward_comm (t u : R) (f : Series R) :
    backward t (forward u f) = forward u (backward t f) := by
  have e := congrArg (backward t) (forward_comm t u (backward t f))
  simpa using e.symm

lemma backward_unit (t : R) (n : ℕ) : backward t (unitSeries R) n = (-t)^n := by
  induction n with
  | zero => simp [backward, unitSeries]
  | succ n ih =>
    rw [backward, ih]
    simp [unitSeries, pow_succ']

def scalar (Z : ι → R) : Signed ι → Series R
  | [] => unitSeries R
  | (i,true)::w => forward (Z i) (scalar Z w)
  | (i,false)::w => backward (Z i) (scalar Z w)

lemma scalar_zero (Z : ι → R) (w : Signed ι) : scalar Z w 0 = 1 := by
  induction w with
  | nil => simp [scalar, unitSeries]
  | cons i w ih =>
    rcases i with ⟨i, b⟩
    cases b <;> simpa only [scalar, forward, backward] using ih

def score (w : Signed ι) (v : ι → R) : R :=
  (w.map fun i => if i.2 then v i.1 else -v i.1).sum

lemma score_add (w : Signed ι) (f g : ι → R) :
    score w (fun i => f i + g i) = score w f + score w g := by
  induction w with
  | nil => simp [score]
  | cons i w ih =>
    simp only [score, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    cases i.2 <;> simp <;> ring

lemma score_mul (w : Signed ι) (c : R) (f : ι → R) :
    score w (fun i => c * f i) = c * score w f := by
  induction w with
  | nil => simp [score]
  | cons i w ih =>
    simp only [score, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    cases i.2 <;> simp [mul_add]

/-- The directional derivative of the scalar prefix at the indicated degree,
expressed as a weighted sum of the scalar series with one factor removed. -/
def grad (Z : ι → R) (w : Signed ι) (V : ι → R) : Series R
  | 0 => 0
  | n+1 => score w (fun i => V i * backward (Z i) (scalar Z w) n)

lemma grad_step_aux (Z : ι → R) (w : Signed ι) (V : ι → R) (n : ℕ)
    (c : R) (D : Series R) :
    score w (fun i => V i * backward (Z i) (forward c D) n) =
      score w (fun i => V i * backward (Z i) D n) +
      c * (if n = 0 then 0 else score w (fun i => V i * backward (Z i) D (n-1))) := by
  simp only [backward_comm]
  cases n with
  | zero => simp [forward]
  | succ n =>
    simp only [forward, Nat.succ_ne_zero, if_false, Nat.succ_sub_one, ← score_mul, ← score_add]
    congr 1
    funext i
    ring

lemma grad_forward (Z : ι → R) (w : Signed ι) (V : ι → R)
    (i : ι) (n : ℕ) :
    grad Z ((i,true)::w) V (n+1) = grad Z w V (n+1) + Z i * grad Z w V n +
      V i * scalar Z w n := by
  rw [grad, scalar]
  have e : ∀ f : ι → R, score ((i,true)::w) f = f i + score w f := by
    intro f
    simp [score]
  rw [e, backward_forward, grad_step_aux, grad]
  cases n <;> simp only [grad, if_true, Nat.succ_ne_zero, if_false, Nat.succ_sub_one] <;> ring

lemma grad_backward (Z : ι → R) (w : Signed ι) (V : ι → R)
    (i : ι) (n : ℕ) :
    grad Z w V (n+1) = grad Z ((i,false)::w) V (n+1) +
      Z i * grad Z ((i,false)::w) V n + V i * scalar Z ((i,false)::w) n := by
  have e := grad_forward Z ((i,false)::w) V i n
  have h : grad Z ((i,true)::(i,false)::w) V (n+1) = grad Z w V (n+1) := by
    simp [grad, scalar, score]
  rwa [h] at e

lemma grad_euler (Z : ι → R) (w : Signed ι) (n : ℕ) :
    grad Z w Z n = n * scalar Z w n := by
  induction w generalizing n with
  | nil =>
    cases n <;> simp [grad, score, scalar, unitSeries]
  | cons i w ih =>
    rcases i with ⟨i,b⟩
    induction n with
    | zero => simp [grad]
    | succ n hn =>
      cases b
      · have h := grad_backward Z w Z i n
        rw [ih, hn] at h
        simp only [scalar, backward, Nat.cast_succ] at h ⊢
        linear_combination -h
      · rw [grad_forward, ih, ih]
        simp only [scalar, forward, Nat.cast_succ]
        ring


lemma grad_add (Z : ι → R) (w : Signed ι) (V U : ι → R) (n : ℕ) :
    grad Z w (V+U) n = grad Z w V n + grad Z w U n := by
  cases n <;> simp [grad, add_mul, score_add]

lemma grad_scale (Z : ι → R) (w : Signed ι) (c : R)
    (V : ι → R) (n : ℕ) :
    grad Z w (c • V) n = c * grad Z w V n := by
  cases n <;> simp [grad, mul_assoc, score_mul]

end PrimeObstruction.Integral
