import WeightedSpectrum.FourLevel

/-! Binary words give every dyadic cylinder, with their literal
length, affine map and probability. This construction is used on
both sides of the strict example. -/

noncomputable section
namespace WeightedSpectrum.Four
open Letter

def binary : ℕ → ℕ → Word
  | 0, _ => []
  | n+1, v => binary n (v / 2) ++ [bit ⟨v % 2, Nat.mod_lt _ (by decide)⟩]

@[simp] theorem binary_length (n v : ℕ) : (binary n v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [binary, ih]

theorem binary_weight {p : Letter → ℝ} {a : ℝ}
    (h : ∀ j, p (bit j) = a) (n v : ℕ) :
    weight p (binary n v) = a^n := by
  induction n generalizing v with
  | zero => simp [binary]
  | succ n ih => simp [binary, ih, h, pow_succ]

namespace System
variable (S : System)

theorem binary_act {n v : ℕ} (hv : v < 2^n) (x : ℝ) :
    S.act (binary n v) x = (x + v) / 2^n := by
  induction n generalizing v x with
  | zero =>
    have : v = 0 := by simpa using hv
    simp [binary, this]
  | succ n ih =>
    have hdiv : v / 2 < 2^n := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mpr
      (by rwa [← pow_succ])
    have h : ((v%2 : ℕ) : ℝ) + 2 * ((v/2 : ℕ) : ℝ) = v := by
      exact_mod_cast Nat.mod_add_div v 2
    rw [binary, act_append, ih hdiv, act_cons, act_nil, letter, pow_succ]
    field_simp
    linarith only [h]

theorem binary_factor (n v : ℕ) :
    weight S.factor (binary n v) = 1/2^n := by
  simpa only [one_div, inv_pow] using
    (binary_weight (p := S.factor) (a := 1/2) (fun _ => rfl) n v)

end System
end WeightedSpectrum.Four
