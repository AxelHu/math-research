import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.Factorization.Basic

/-!
# The arithmetic of a chosen step

A step is selected to be one modulo every prime in the denominator.
The associated core records the exact primary exponents already present.
-/

namespace SparseReturns

variable {d g p r h m : ℕ}

def core (d g : ℕ) := d.gcd (g-1)

def smaller (d g h r : ℕ) := d / d.gcd ((g^r-1)^h)

structure StepData (d g : ℕ) : Prop where
  pos : 0 < d
  cop : d.Coprime 6
  act : 1 < g
  hits : ∀ p ∈ d.primeFactors, p ∣ g-1

theorem StepData.odd (s : StepData d g) (hp : p ∈ d.primeFactors) : Odd p := by
  apply (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two
  rintro rfl
  have he : Nat.Coprime 2 6 := s.cop.of_dvd_left (Nat.mem_primeFactors.mp hp).2.1
  exact (by decide : ¬Nat.Coprime 2 6) he

theorem StepData.core_pos (s : StepData d g) : 0 < core d g :=
  Nat.gcd_pos_of_pos_left _ s.pos

theorem core_dvd (d g : ℕ) : core d g ∣ d := Nat.gcd_dvd_left _ _

theorem smaller_dvd (d g h r : ℕ) : smaller d g h r ∣ d :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

theorem smaller_pos (hd : 0 < d) (g h r : ℕ) : 0 < smaller d g h r :=
  Nat.div_pos (Nat.le_of_dvd hd (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hd)

theorem StepData.core_exponent (s : StepData d g) (p : ℕ) :
    (core d g).factorization p = min (d.factorization p) ((g-1).factorization p) := by
  rw [core, Nat.factorization_gcd s.pos.ne' (Nat.sub_ne_zero_of_lt s.act),
    Finsupp.inf_apply]

theorem StepData.charge (s : StepData d g) (hp : p ∈ d.primeFactors) :
    1 ≤ (core d g).factorization p := by
  have h := Nat.mem_primeFactors.mp hp
  apply h.1.factorization_pos_of_dvd s.core_pos.ne'
  exact Nat.dvd_gcd h.2.1 (s.hits p hp)

theorem StepData.lift (s : StepData d g) (hp : p ∈ d.primeFactors) (hr : 0 < r) :
    (g^r-1).factorization p = (g-1).factorization p + r.factorization p := by
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hn : ¬p ∣ g := by
    intro hd
    have ht := Nat.dvd_sub hd (s.hits p hp)
    have he : g-(g-1) = 1 := by have := s.act; omega
    exact hp'.not_dvd_one (he ▸ ht)
  haveI : Fact p.Prime := ⟨hp'⟩
  simp only [Nat.factorization_def _ hp']
  simpa only [one_pow] using padicValNat.pow_sub_pow (s.odd hp) s.act
    (s.hits p hp) hn hr.ne'

theorem StepData.remaining (s : StepData d g) (hp : p ∈ d.primeFactors)
    (hr : 0 < r) (h : ℕ) :
    (smaller d g h r).factorization p =
      d.factorization p - h*((core d g).factorization p + r.factorization p) := by
  have hg : 1 < g^r := one_lt_pow₀ s.act hr.ne'
  rw [smaller, Nat.factorization_div (Nat.gcd_dvd_left _ _),
      Finsupp.tsub_apply,
      Nat.factorization_gcd s.pos.ne' (pow_ne_zero h (Nat.sub_ne_zero_of_lt hg)),
      Finsupp.inf_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      s.lift hp hr, s.core_exponent]
  change d.factorization p - min (d.factorization p) (h*((g-1).factorization p+r.factorization p)) = _
  by_cases hc : d.factorization p ≤ (g-1).factorization p
  · rw [min_eq_left hc]
    by_cases hh : h = 0
    · simp [hh]
    · have h₁ := Nat.mul_le_mul_right (d.factorization p + r.factorization p)
        (show 1 ≤ h by omega)
      have h₂ := Nat.mul_le_mul_left h (Nat.add_le_add_right hc (r.factorization p))
      omega
  · rw [min_eq_right (le_of_not_ge hc)]
    omega

theorem StepData.period (s : StepData d g) (hm : m ∣ d)
    (hr : 0 < r) (h : m ∣ g^r-1) : m ∣ core d g * r := by
  have hm' := Nat.pos_of_dvd_of_pos hm s.pos
  have hg : 1 < g^r := one_lt_pow₀ s.act hr.ne'
  apply (Nat.factorization_le_iff_dvd hm'.ne' (mul_pos s.core_pos hr).ne').mp
  intro p
  by_cases hp : p ∈ d.primeFactors
  · have hd := (Nat.factorization_le_iff_dvd hm'.ne' s.pos.ne').mpr hm p
    have hh := (Nat.factorization_le_iff_dvd hm'.ne' (Nat.sub_ne_zero_of_lt hg)).mpr h p
    rw [s.lift hp hr] at hh
    rw [Nat.factorization_mul s.core_pos.ne' hr.ne', Finsupp.add_apply, s.core_exponent]
    omega
  · have hz : m.factorization p = 0 := by
      by_contra he
      have h' := (Nat.factorization_eq_zero_iff m p).not.mp he
      push Not at h'
      exact hp (Nat.mem_primeFactors.mpr ⟨h'.1, dvd_trans h'.2.1 hm, s.pos.ne'⟩)
    rw [hz]
    exact Nat.zero_le _

end SparseReturns
