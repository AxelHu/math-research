import PrimeObstruction.IntegralPrefix

/-! # A directional form of the triangular Magnus substitution

The upper entry is evaluated against Y. Its derivative in the scalar
direction V is polar. Antisymmetrizing that derivative gives area. -/

noncomputable section
namespace PrimeObstruction.Integral

variable {R : Type*} [CommRing R] {ι : Type*}

def upper (n : ℕ) (Z Y : ι → R) : Signed ι → R
  | [] => 0
  | (i,true)::w => upper n Z Y w + Y i * scalar Z w n
  | (i,false)::w => upper n Z Y w - Y i * scalar Z ((i,false)::w) n

def polar (n : ℕ) (Z Y V : ι → R) : Signed ι → R
  | [] => 0
  | (i,true)::w => polar n Z Y V w + Y i * grad Z w V n
  | (i,false)::w => polar n Z Y V w - Y i * grad Z ((i,false)::w) V n

def area (n : ℕ) (Z Y V : ι → R) (w : Signed ι) : R :=
  polar n Z Y V w - polar n Z V Y w

lemma polar_radial (n : ℕ) (Z Y : ι → R) (w : Signed ι) :
    polar n Z Y Z w = n * upper n Z Y w := by
  induction w with
  | nil => simp [polar, upper]
  | cons i w ih =>
    rcases i with ⟨i,b⟩
    cases b <;> simp only [polar, upper, ih, grad_euler] <;> ring

lemma grad_succ (n : ℕ) (Z Y : ι → R) (w : Signed ι) :
    grad Z w Y (n+1) = polar n Z Z Y w + upper n Z Y w := by
  induction w with
  | nil => simp [grad, score, polar, upper]
  | cons i w ih =>
    rcases i with ⟨i,b⟩
    cases b
    · simp only [polar, upper]
      linear_combination ih - grad_backward Z w Y i n
    · rw [grad_forward, ih, upper, polar]
      ring

lemma area_skew (n : ℕ) (Z Y V : ι → R) (w : Signed ι) :
    area n Z Y V w = -area n Z V Y w := by simp [area]

lemma area_add (n : ℕ) (Z Y U V : ι → R) (w : Signed ι) :
    area n Z (Y+U) V w = area n Z Y V w + area n Z U V w := by
  unfold area
  induction w with
  | nil => simp [polar]
  | cons i w ih =>
    rcases i with ⟨i,b⟩
    cases b <;> simp only [polar, Pi.add_apply, grad_add] <;> linear_combination ih

lemma area_scale (n : ℕ) (Z Y V : ι → R) (c : R) (w : Signed ι) :
    area n Z (c • Y) V w = c * area n Z Y V w := by
  unfold area
  induction w with
  | nil => simp [polar]
  | cons i w ih =>
    rcases i with ⟨i,b⟩
    cases b <;> simp only [polar, Pi.smul_apply, smul_eq_mul, grad_scale] <;>
      linear_combination ih


/-- Integer Euler contraction, before any reduction modulo a prime. -/
lemma area_score (t : ℕ) (Z V : ι → R) (l : Signed ι)
    (he : ∀ n ≤ t, scalar Z l n = unitSeries R n) :
    area t Z Z V l = score l (fun i => V i * (-Z i)^t) -
      ((t+1 : ℕ) : R) * upper t Z V l := by
  have hb (i : ι) (n : ℕ) (hn : n ≤ t) :
      backward (Z i) (scalar Z l) n = backward (Z i) (unitSeries R) n := by
    induction n with
    | zero => exact he 0 hn
    | succ n ih => rw [backward, he (n+1) hn, ih (by omega), backward]
  have h : grad Z l V (t+1) = score l (fun i => V i * (-Z i)^t) := by
    simp only [grad, fun i => hb i t le_rfl, backward_unit]
  rw [area, polar_radial, ← h, grad_succ, Nat.cast_succ]
  ring

end PrimeObstruction.Integral
