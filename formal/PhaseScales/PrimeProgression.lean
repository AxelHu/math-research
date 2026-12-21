import PhaseScales.SplitRadius
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.PrimesCongruentOne

/-!
# Arbitrarily large primes with a controlled norm radius

Choose the upper bound first, and only then prescribe how large the
ambient prime must be. This order of quantifiers permits a comparison
with any desired growth function.
-/

namespace PhaseScales

variable {p q : ℕ}

private theorem prescribe (m n : ℕ) (hm : 0 < m) (hq : Split q) (hmq : m < q) :
    ∃ p > n, p.Prime ∧ p ≡ 1 [MOD m] ∧ ¬ IsSquare (p : ZMod q) := by
  letI : Fact q.Prime := ⟨hq.1⟩
  have h₂ : ringChar (ZMod q) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]
    have := hq.2
    omega
  obtain ⟨r,hr⟩ := quadraticChar_exists_neg_one h₂
  have hns := quadraticChar_neg_one_iff_not_isSquare.mp hr
  have hcop : m.Coprime q :=
    (hq.1.coprime_iff_not_dvd.mpr (fun h => hmq.not_ge (Nat.le_of_dvd hm h))).symm
  let a := Nat.chineseRemainder hcop 1 r.val
  have ham : a.val.Coprime m :=
    Nat.coprime_of_mul_modEq_one 1 (by rw [mul_one]; exact a.property.1)
  have har : (a.val : ZMod q) = r :=
    ((ZMod.natCast_eq_natCast_iff _ _ _).mpr a.property.2).trans (ZMod.natCast_zmod_val _)
  have haq : a.val.Coprime q := by
    apply Nat.Coprime.symm
    apply hq.1.coprime_iff_not_dvd.mpr
    intro hd
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    exact hns ((har.symm.trans hz).symm ▸ IsSquare.zero)
  obtain ⟨p,hpn,hp,hpa⟩ := Nat.forall_exists_prime_gt_and_modEq n
    (mul_ne_zero hm.ne' hq.1.ne_zero) (ham.mul_right haq)
  have hpm := (hpa.of_dvd (dvd_mul_right m q)).trans a.property.1
  have hpq := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hpa.of_dvd (dvd_mul_left q m))
  exact ⟨p,hpn,hp,hpm,by rw [hpq,har]; exact hns⟩

private theorem radius_lower [Fact p.Prime] (hp : p % 8 = 1) (B : ℕ)
    (hm : p ≡ 1 [MOD (2 * B ^ 2 + 8).factorial]) : B < normRadius p := by
  by_contra! hb
  let r := splitPrime p
  have hr : NegativeSplit p r := splitPrime_spec hp
  letI : Fact r.Prime := ⟨hr.1.1⟩
  have h₂ : r ≠ 2 := by have := hr.1.2; omega
  have hle : r ≤ 2 * B ^ 2 :=
    (splitPrime_bounds hp).2.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _))
  have hd := Nat.dvd_factorial hr.1.1.pos (show r ≤ 2 * B ^ 2 + 8 by omega)
  have hpr : (p : ZMod r) = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ _).mpr (hm.of_dvd hd)
  apply quadraticChar_neg_one_iff_not_isSquare.mp hr.2
  rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega) h₂, hpr]
  exact IsSquare.one

/-- The finite upper bound H depends on B alone. The progression contains
primes beyond every prescribed threshold. -/
theorem primes_with_radius (B : ℕ) :
    ∃ H : ℕ, ∀ n : ℕ, ∃ (p : ℕ) (_ : Fact p.Prime),
      p > n ∧ p % 8 = 1 ∧ B < normRadius p ∧ normRadius p ≤ H := by
  let m := (2 * B ^ 2 + 8).factorial
  obtain ⟨q,hq,hqm,hq₈⟩ := Nat.exists_prime_gt_modEq_one m (by decide : 8 ≠ 0)
  have hq' : Split q := ⟨hq, Or.inl hq₈⟩
  letI : Fact q.Prime := ⟨hq⟩
  refine ⟨q.sqrt,fun n => ?_⟩
  obtain ⟨p,hpn,hp,hpm,hns⟩ := prescribe m n (Nat.factorial_pos _) hq' hqm
  letI : Fact p.Prime := ⟨hp⟩
  have hd : 8 ∣ m := Nat.dvd_factorial (by decide) (by omega)
  have h₈ : p % 8 = 1 := hpm.of_dvd hd
  have hneg : NegativeSplit p q := by
    refine ⟨hq', quadraticChar_neg_one_iff_not_isSquare.mpr ?_⟩
    rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega)
      (show q ≠ 2 by have : q % 8 = 1 := hq₈; omega)]
    exact hns
  exact ⟨p,inferInstance,hpn,h₈,radius_lower h₈ B hpm,radius_le_sqrt_split h₈ hneg⟩

end PhaseScales
