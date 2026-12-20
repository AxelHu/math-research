import Mathlib.NumberTheory.Multiplicity
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

/-!
# The primary part for primes dividing P+1

The exponent calculation holds after multiplying by any further
nonnegative integer. This allows the same argument to handle the
filtered circle law without computing a new reduced denominator.
-/

namespace TwoStrips

variable {P p e b a n c : ℕ}

def jump (P n : ℕ) : ℕ := (2*P+1)^(2*n) - 1

theorem jump_cast (P n : ℕ) :
    (jump P n : ℤ) = (2*(P : ℤ)+1)^(2*n) - 1 := by
  unfold jump
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega))]
  push_cast
  rfl

theorem jump_valuation (hp : p.Prime) (hh : p ∣ P+1) (n : ℕ) :
    emultiplicity p (jump P n) = emultiplicity p (4*(P+1)*n) := by
  have h₀ : (p : ℤ) ∣ (P : ℤ)+1 := by exact_mod_cast hh
  have hn : ¬ (p : ℤ) ∣ 1 := by exact_mod_cast hp.not_dvd_one
  have hp' := Nat.prime_iff_prime_int.mp hp
  have hP : ¬ (p : ℤ) ∣ P := fun h => hn (by simpa using dvd_sub h₀ h)
  let q : ℤ := (2*(P : ℤ)+1)^2
  have he : q-1 = (4*((P : ℤ)+1))*P := by dsimp [q]; ring
  have hd : (p : ℤ) ∣ q-1 := by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h₀ _) _
  have hq : ¬ (p : ℤ) ∣ q := fun h => hn (by simpa using dvd_sub h hd)
  have hpow : emultiplicity (p : ℤ) (q^n-1) =
      emultiplicity (p : ℤ) (q-1) + emultiplicity p n := by
    by_cases h2 : p = 2
    · subst p
      have h4 : 4 ∣ q-1 := by rw [he]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
      have hq₂ : ¬ (2 : ℤ) ∣ q := by simpa using hq
      have h' := Int.two_pow_sub_pow' n h4 hq₂
      rw [one_pow] at h'
      rw [← Int.natCast_emultiplicity 2 n]
      simpa using h'
    · simpa only [one_pow] using
        Int.emultiplicity_pow_sub_pow hp (hp.odd_of_ne_two h2) hd hq n
  rw [← Int.natCast_emultiplicity, jump_cast, pow_mul]
  change emultiplicity (p : ℤ) (q^n-1) = _
  rw [hpow, he, emultiplicity_mul hp', emultiplicity_eq_zero.mpr hP, add_zero]
  rw [emultiplicity_mul hp.prime, ← Int.natCast_emultiplicity p (4*(P+1))]
  push_cast
  rfl

def Supported (e h : ℕ) : Prop := ∃ j : ℕ, e ∣ h^j

theorem supported_jump (h : Supported e (P+1)) (c n : ℕ) :
    e ∣ c*jump P n ↔ e ∣ c*(4*(P+1)*n) := by
  obtain ⟨j,hj⟩ := h
  rw [Nat.dvd_iff_prime_pow_dvd_dvd, Nat.dvd_iff_prime_pow_dvd_dvd (c*(4*(P+1)*n)) e]
  refine forall_congr' fun p => forall_congr' fun k =>
    forall_congr' fun hp => forall_congr' fun hk => ?_
  by_cases hk₀ : k = 0
  · simp [hk₀]
  have hd := hp.dvd_of_dvd_pow ((dvd_pow_self p hk₀).trans (hk.trans hj))
  rw [pow_dvd_iff_le_emultiplicity, pow_dvd_iff_le_emultiplicity,
    emultiplicity_mul hp.prime, emultiplicity_mul hp.prime, jump_valuation hp hd]

theorem grid_divides_jump (P n : ℕ) : P+1 ∣ jump P n := by
  have hh : Supported (P+1) (P+1) := ⟨1, by simp⟩
  have h := supported_jump hh 1 n
  rw [one_mul, one_mul] at h
  exact h.mpr (dvd_mul_of_dvd_left (dvd_mul_left _ _) _)

theorem complement_divides_jump (hb : (2*P+1).Coprime b) (n : ℕ) :
    b ∣ jump P (b.totient*n) := by
  have hm := (Nat.ModEq.pow_totient hb).pow (2*n)
  rw [← pow_mul, one_pow, show b.totient*(2*n) = 2*(b.totient*n) by ring] at hm
  exact (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by omega))).mp hm.symm

/-- A failure of the claimed divisibility gives a translation in the
cyclic action. It suffices to increase the exponent by powers of P+1,
stopping immediately before the target congruence is first attained. -/
theorem square_zero_step (he : Supported e (P+1)) (hb : b.Coprime (P+1))
    (l : ℕ) (hjump : ∀ n, b ∣ c*jump P (l*n)) (hnot : ¬ e ∣ c*(4*(P+1)*l)) :
    ∃ m, ¬ e*b ∣ c*jump P m ∧ e*b ∣ c*(jump P m)^2 := by
  classical
  obtain ⟨j,hj⟩ := he
  have he' : Supported e (P+1) := ⟨j,hj⟩
  have hcop : e.Coprime b := Nat.Coprime.coprime_dvd_left hj (hb.symm.pow_left j)
  have hex : ∃ k : ℕ, e ∣ c*(4*(P+1)*(l*(P+1)^k)) := by
    refine ⟨j,?_⟩
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hj _) _) _
  have hpos : 0 < Nat.find hex := by
    by_contra! hz
    have hd := Nat.find_spec hex
    rw [Nat.eq_zero_of_le_zero hz, pow_zero, mul_one] at hd
    exact hnot hd
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
  let m := l*(P+1)^k
  have hd : e ∣ (c*(P+1)) * (4*(P+1)*m) := by
    have hh := Nat.find_spec hex
    rw [hk, pow_succ] at hh
    dsimp [m]
    convert hh using 1
    ring
  have h₁ := (supported_jump he' _ _).mpr hd
  have h₂ : e ∣ c*(jump P m)^2 := by
    obtain ⟨u,hu⟩ := grid_divides_jump P m
    apply h₁.trans
    refine ⟨u, ?_⟩
    rw [hu]
    ring
  have h₃ : b ∣ c*(jump P m)^2 := by
    rw [sq, ← mul_assoc]
    exact dvd_mul_of_dvd_left (hjump _) _
  refine ⟨m, ?_, hcop.mul_dvd_of_dvd_of_dvd h₂ h₃⟩
  intro hh
  apply Nat.find_min hex (show k < Nat.find hex by omega)
  exact (supported_jump he' _ _).mp ((dvd_mul_right e b).trans hh)

end TwoStrips
