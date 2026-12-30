module

public import PriceSpike.Upper

/-! Divisibility of the integer lift of a cyclic coordinate on powers of
the augmentation ideal. One initial difference is free. Every further
block of at most p−1 differences contributes at least one factor of p. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Low

open PhasePrices.Polar

variable {p n : ℕ} [hp : Fact p.Prime]

/-- The least nonnegative representative, considered as an integer. -/
def digit (x : ZMod p) : ℤ := x.val

private theorem second_dvd {x : Table ℤ (ZMod p)} (hx : x ∈ aug ℤ (ZMod p) ^ 2) :
    (p : ℤ) ∣ eval digit x := by
  refine power_ind 1 (P := fun y => (p : ℤ) ∣ eval digit y) ?_ ?_ ?_ hx
  · intro u v hu hv
    rw [map_add]
    exact dvd_add hu hv
  · intro c u hu
    rw [map_smul,smul_eq_mul]
    exact dvd_mul_of_dvd_right hu _
  intro v
  rw [Fin.prod_univ_two,eval_pair,← CharP.intCast_eq_zero_iff (ZMod p) p]
  simp [digit]

/-- A length n cyclic difference is divisible by p^a, with
n ≤ 1+a(p−1). This form adds directly across independent axes. -/
theorem digit_dvd {x : Table ℤ (ZMod p)} (hx : x ∈ aug ℤ (ZMod p) ^ n) :
    ∃ a : ℕ, n ≤ 1+a*(p-1) ∧ (p : ℤ)^a ∣ eval digit x := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases h : n ≤ 1
    · exact ⟨0, by simpa using h, by simp⟩
    have hp' := hp.out.one_lt
    by_cases hs : n ≤ p
    · refine ⟨1, ?_, by rw [pow_one]; exact second_dvd (Ideal.pow_le_pow_right (by omega) hx)⟩
      rw [one_mul]
      omega
    have hc := Spike.carry_power (Module.Basis.singleton (Fin 1) (ZMod p))
      (n := n) (by omega) hx
    obtain ⟨y,hy,rfl⟩ := Ideal.mem_span_singleton_mul.mp hc
    obtain ⟨a,ha,hdiv⟩ := ih (n-(p-1)) (by omega) hy
    refine ⟨a+1, ?_, ?_⟩
    · rw [Nat.succ_mul]
      omega
    rw [← nsmul_eq_mul,map_nsmul,nsmul_eq_mul,pow_succ']
    exact mul_dvd_mul_left _ hdiv

end PhasePrices.Low
