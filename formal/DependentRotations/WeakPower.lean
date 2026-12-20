import DependentRotations.Dyadic

/-!
# Dyadic bounds for weak variation

All budgets are squared. At depth d the allowed energy is B * r^d.
The choice r = √2 gives the weak fourth variation scale.
-/

noncomputable section
namespace DependentRotations
open Finset

variable {E : Type*} [NormedAddCommGroup E] {N : ℕ}
  {x : ℕ → E} {B r a : ℝ}

def DyadicLE (N : ℕ) (x : ℕ → E) (r B : ℝ) : Prop :=
  ∀ (d : ℕ) (t : ℕ → ℕ), t 0 = 0 → Monotone t → t (2^d) ≤ N →
    energy (x ∘ t) (2^d) ≤ r^d * B

lemma DyadicLE.first (h : DyadicLE N x r B) : ‖x 0‖^2 ≤ B := by
  simpa [energy] using h 0 (fun _ => 0) rfl monotone_const (Nat.zero_le _)

lemma DyadicLE.nonneg (h : DyadicLE N x r B) : 0 ≤ B :=
  (sq_nonneg _).trans h.first

lemma dyadic_const (hr : 1 ≤ r) (N : ℕ) (v : E) :
    DyadicLE N (fun _ => v) r (‖v‖^2) := by
  intro d t _ _ _
  simpa [energy] using le_mul_of_one_le_left (sq_nonneg ‖v‖) (one_le_pow₀ (n := d) hr)

private lemma step {u v w s : ℝ} (ha : 0 < a) (hr : (a+1)^2 ≤ a^2*r)
    (hs : 0 ≤ s) (hu : u ≤ (a+1)^2*s) (hv : v ≤ r*s)
    (hw : a*w ≤ (a+1)*u + a*(a+1)*v) : w ≤ (a+1)^2*(r*s) := by
  apply le_of_mul_le_mul_left _ ha
  calc
    a*w ≤ (a+1)*((a+1)^2*s) + a*(a+1)*(r*s) :=
      hw.trans (add_le_add (mul_le_mul_of_nonneg_left hu (by positivity))
        (mul_le_mul_of_nonneg_left hv (by positivity)))
    _ ≤ (a+1)*(a^2*r*s) + a*(a+1)*(r*s) :=
      add_le_add_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hr hs)
        (by positivity)) _
    _ = _ := by ring

variable {𝕜 : Type*} [RCLike 𝕜] [InnerProductSpace 𝕜 E] {P : ℕ → E →L[𝕜] E}

theorem Chain.power_jumps (hp : Chain N P) (hx : DyadicLE N x r B)
    (ha : 0 < a) (hr : 1 ≤ r) (hg : (a+1)^2 ≤ a^2*r)
    (d : ℕ) (t : ℕ → ℕ) (h0 : t 0 = 0) (ht : Monotone t) (hm : t (2^d) ≤ N) :
    jumpSum P x t (2^d) ≤ (a+1)^2*(r^d*B) := by
  induction d generalizing t with
  | zero =>
    have hu := hp.gap (t 0) (t 1) (ht (by decide)) (by simpa using hm) (x (t 0))
    have hb := le_mul_of_one_le_left hx.nonneg
      (show 1 ≤ (a+1)^2 by nlinarith only [ha,sq_nonneg a])
    rw [h0] at hu
    simpa [jumpSum, jump,h0] using hu.trans (hx.first.trans hb)
  | succ d ih =>
    have hv := hx (d+1) t h0 ht hm
    rw [pow_succ'] at hm
    rw [pow_succ' (2:ℕ),pow_succ' r,mul_assoc] at hv
    rw [pow_succ' (2:ℕ),pow_succ' r,mul_assoc]
    have ht' : Monotone (fun j => t (2*j)) := fun _ _ h => ht (Nat.mul_le_mul_left _ h)
    exact step ha hg (mul_nonneg (pow_nonneg (zero_le_one.trans hr) _) hx.nonneg)
      (ih _ (by simpa using h0) ht' hm) hv (hp.pair_sum ha.le ht hm x)

end DependentRotations
