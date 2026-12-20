import BoundedRemainder.Transport

/-! Exact integer carries for a single digit and its suffix. -/

namespace BoundedRemainder

def tailWord (p n r : ℕ) := r % p^n

def digit (p n r : ℕ) := r / p^n % p

theorem extend_tail (p n r : ℕ) :
    tailWord p (n+1) r = tailWord p n r + p^n * digit p n r := by
  unfold tailWord digit
  rw [pow_succ, ← Nat.mod_mul_right_div_self r (p^n) p]
  have h := Nat.mod_add_div (r % (p^n*p)) (p^n)
  rw [Nat.mod_mul_right_mod] at h
  exact h.symm

theorem tail_pair (p n r s : ℕ) :
    tailWord p (n+1) r = tailWord p (n+1) s ↔
      tailWord p n r = tailWord p n s ∧ digit p n r = digit p n s := by
  constructor
  · intro h
    unfold tailWord at h
    rw [pow_succ] at h
    refine ⟨?_, ?_⟩
    · simpa only [Nat.mod_mul_right_mod, tailWord] using congrArg (· % p^n) h
    · simpa only [Nat.mod_mul_right_div_self, digit] using congrArg (· / p^n) h
  · rintro ⟨h, k⟩
    rw [extend_tail, extend_tail p n s, h, k]

theorem new_tail {p m a z r r' n : ℕ} (hn : n ≤ m)
    (h : r' ≡ a*r + z [MOD p^m]) :
    tailWord p n r' = (a * tailWord p n r + z) % p^n := by
  have he := h.of_dvd (pow_dvd_pow p hn)
  have hr : r ≡ tailWord p n r [MOD p^n] := by
    change r % p^n = (r % p^n) % p^n
    rw [Nat.mod_mod]
  exact he.trans ((hr.mul_left a).add_right z)

theorem new_digit {p m a z r r' n : ℕ} (hp : 0 < p) (hn : n < m)
    (h : r' ≡ a*r + z [MOD p^m]) :
    digit p n r' ≡ a * digit p n r + (a*tailWord p n r + z)/p^n [MOD p] := by
  have he : r' % (p^n * p) = (a*r+z) % (p^n * p) := by
    rw [← pow_succ]
    exact h.of_dvd (pow_dvd_pow p hn)
  have hd := congrArg (· / p^n) he
  simp only [Nat.mod_mul_right_div_self] at hd
  have hdv : (a*r + z)/p^n = a*(r/p^n) + (a*tailWord p n r + z)/p^n := by
    have hid : a*r + z = p^n * (a*(r/p^n)) + (a*tailWord p n r + z) := by
      unfold tailWord
      calc
        _ = a * (p^n * (r / p^n) + r % p^n) + z := by rw [Nat.div_add_mod]
        _ = _ := by ring
    rw [hid, Nat.mul_add_div (pow_pos hp n)]
  rw [hdv] at hd
  have hr : r / p^n ≡ digit p n r [MOD p] := by
    change (r / p^n) % p = ((r / p^n) % p) % p
    rw [Nat.mod_mod]
  have hl : digit p n r' ≡ a*(r/p^n) + (a*tailWord p n r + z)/p^n [MOD p] := by
    change ((r'/p^n) % p) % p = _
    rw [Nat.mod_mod, hd]
  exact hl.trans ((hr.mul_left a).add_right _)

variable {Ω : Type*} {s : Finset Ω}

theorem refined_entropy {p p₀ m n a : ℕ} (hp : 0 < p) (hn : n < m)
    (hd : p₀ ∣ p) (hc : Nat.Coprime p₀ a)
    (R R' Z : Ω → ℕ) (h : ∀ x ∈ s, R' x ≡ a*R x + Z x [MOD p^m]) (w : Ω → ℝ) :
    let B := tailWord p n ∘ R
    let D := fun x => digit p n (R x) % p₀
    let D' := fun x => digit p n (R' x) % p₀
    entropy s w (join (join B Z) D) = entropy s w (join (join B Z) D') := by
  dsimp
  apply entropy_congr
  intro x hx y hy
  simp only [join, Function.comp_apply, Prod.mk.injEq]
  refine and_congr_right fun he => ?_
  have h₁ := (new_digit hp hn (h x hx)).of_dvd hd
  have h₂ := (new_digit hp hn (h y hy)).of_dvd hd
  rw [he.1, he.2] at h₁
  exact carry_iff hc h₁ h₂

end BoundedRemainder
