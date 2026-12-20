import SparseReturns.Main
import Mathlib.FieldTheory.Finite.Basic

/-!
# From a reachable principal residue to a short step

Reducing each exponent modulo the totient of f squared preserves the
gcd needed by the argument. A residue is needed only on d itself.
-/

open Real FibreEntropy MeasureTheory

namespace SparseReturns
noncomputable section

variable {f d g : ℕ} {T R : ℝ}

structure Conductor (d f : ℕ) : Prop where
  pos : 0 < f
  divides : f ∣ d
  primes : ∀ p ∈ d.primeFactors, p ∣ f
  reaches : ∃ i j : ℕ, 2^i*3^j ≡ 1+f [MOD d]

theorem short_power {a n : ℕ} (hn : 0 < n) (ha : a.Coprime n) (i : ℕ) :
    ∃ j : ℕ, j ≤ n ∧ a^j ≡ a^i [MOD n] := by
  refine ⟨i % n.totient, (Nat.mod_lt _ (Nat.totient_pos.mpr hn)).le.trans
    (Nat.totient_le _), ?_⟩
  have he := (Nat.ModEq.pow_totient ha).pow (i/n.totient)
  rw [one_pow, ← pow_mul] at he
  have h := he.mul_left (a^(i%n.totient))
  rw [← pow_add, Nat.mod_add_div, mul_one] at h
  exact h.symm

theorem Conductor.keep (hf : Conductor d f) (hd : d ≠ 0)
    (hg : 1 ≤ g) (he : g ≡ 1+f [MOD d.gcd (f^2)]) :
    core d g = f := by
  have hsub : g-1 ≡ f [MOD d.gcd (f^2)] := by
    have hh := Nat.ModEq.sub hg (show 1 ≤ 1+f by omega) he (Nat.ModEq.refl 1)
    simpa using hh
  have h₀ : f ∣ d.gcd (f^2) := Nat.dvd_gcd hf.divides (by rw [sq]; exact dvd_mul_right _ _)
  have h₁ : f ∣ core d g := Nat.dvd_gcd hf.divides ((hsub.dvd_iff h₀).mpr (dvd_refl f))
  by_cases h₂ : core d g/f = 1
  · have ha := Nat.mul_div_cancel' h₁
    rw [h₂, mul_one] at ha
    exact ha.symm
  obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd h₂
  have hp' : f*p ∣ core d g := by
    have he' := Nat.mul_dvd_mul_left f hpd
    rwa [Nat.mul_div_cancel' h₁] at he'
  have hfd := dvd_trans hp' (core_dvd d g)
  have hpf := hf.primes p (Nat.mem_primeFactors.mpr
    ⟨hp, dvd_trans (dvd_mul_left p f) hfd, hd⟩)
  have hgcd := Nat.dvd_gcd hfd (show f*p ∣ f^2 by rw [sq]; exact Nat.mul_dvd_mul_left f hpf)
  have hfinal := (hsub.dvd_iff hgcd).mp (dvd_trans hp' (Nat.gcd_dvd_right d (g-1)))
  have hbad : p ∣ 1 := Nat.dvd_of_mul_dvd_mul_left hf.pos (by simpa using hfinal)
  exact (hp.not_dvd_one hbad).elim

theorem Conductor.accessible (hf : Conductor d f) (hc : d.Coprime 6)
    (hstrict : f < d) (hF : log f ≤ T^2/(2000*log d)) :
    Accessible T d := by
  obtain ⟨a,b,h⟩ := hf.reaches
  have hc' := (hc.of_dvd_left hf.divides).pow_left 2
  have hp : 0 < f^2 := pow_pos hf.pos _
  obtain ⟨i,hi,he⟩ := short_power hp (show Nat.Coprime 2 (f^2) from
    (hc'.of_dvd_right (by decide : 2 ∣ 6)).symm) a
  obtain ⟨j,hj,he'⟩ := short_power hp (show Nat.Coprime 3 (f^2) from
    (hc'.of_dvd_right (by decide : 3 ∣ 6)).symm) b
  have hg : 1 ≤ 2^i*3^j := Nat.succ_le_of_lt (by positivity)
  have hk := hf.keep (lt_trans hf.pos hstrict).ne' hg (((he.mul he').of_dvd (Nat.gcd_dvd_right d _)).trans
    (h.of_dvd (Nat.gcd_dvd_left d _)))
  have hd : 0 < d := lt_trans hf.pos hstrict
  refine ⟨i,j,⟨hd,hc,?_,?_⟩,by rw [hk]; exact max_le hi hj,by rwa [hk]⟩
  · by_contra! hu
    have h₀ := le_antisymm hu hg
    rw [core,h₀] at hk
    simp at hk
    omega
  · intro p hmem
    have hfd : f ∣ 2^i*3^j-1 := hk ▸ Nat.gcd_dvd_right d (2^i*3^j-1)
    exact dvd_trans (hf.primes p hmem) hfd

end
end SparseReturns
