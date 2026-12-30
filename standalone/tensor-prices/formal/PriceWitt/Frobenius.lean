module

public import PriceWitt.Generate

/-! Changes of weight under Frobenius and digit products. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Witt

open PhasePrices.Polar AddMonoidAlgebra Finset

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [Fintype K] [CharP K p]

local notation "O" => WittVector p K
local notation "χ" => WittVector.teichmuller p
local notation "ρ" => WittVector.constantCoeff (p := p) (R := K)

omit [Fintype K] in
theorem witt_charZero : CharZero O := by
  let _ : CharP O 0 := ⟨fun n => by
    rw [Nat.zero_dvd]
    by_cases h : n = 0
    · simp [h]
    exact iff_of_false (witt_natCast_ne_zero (Nat.pos_of_ne_zero h)) h⟩
  exact CharP.charP_to_charZero O

theorem theta_cancel_pow (k d : ℕ) {x : Table O K} (hx : x ∈ aug O K)
    (h : theta p K k ^ d * x = 0) : x = 0 := by
  induction d with
  | zero => simpa using h
  | succ d ih =>
    rw [pow_succ', mul_assoc] at h
    exact ih (theta_cancel k ((aug O K).mul_mem_left _ hx) h)

theorem theta_pow_ne_zero (k d : ℕ) : theta p K k ^ d ≠ 0 := by
  intro h
  apply theta_ne_zero p K k
  exact theta_cancel_pow k d (theta_mem p K k) (by rw [h, zero_mul])

theorem jacobi_ne_zero (i j : ℕ) : jacobi p K i j ≠ 0 := by
  intro h
  apply theta_ne_zero p K j
  exact theta_cancel i (theta_mem p K j) (by rw [theta_mul, h, zero_smul])

omit [Fintype K] hp in
theorem table_charP : CharP (Table K K) p := by
  refine ⟨fun n => ?_⟩
  rw [← CharP.cast_eq_zero_iff K p]
  have h : (n : Table K K) = single 0 (n : K) := by
    rw [← mul_one (n : Table K K), ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul K,
      one_def, smul_single', mul_one]
  rw [h]
  simp

omit [Fintype K] in
theorem pt_pow (t : K) (n : ℕ) : pt K t ^ n = pt K (n • t) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, ih, succ_nsmul, pt_sum]

omit [Fintype K] in
/-- The characteristic-power map kills the augmentation ideal in the residue ring. -/
theorem aug_pow_zero {x : Table K K} (hx : x ∈ aug K K) : x ^ p = 0 := by
  let _ : CharP (Table K K) p := table_charP
  refine aug_ind (P := fun z => z ^ p = 0) ?_ ?_ ?_ hx
  · intro a b ha hb
    rw [add_pow_char, ha, hb, zero_add]
  · intro c a ha
    rw [smul_pow, ha, smul_zero]
  · intro v
    rw [step, sub_pow_char, pt_pow, nsmul_eq_mul, CharP.cast_eq_zero K p,
      zero_mul, pt_zero, one_pow, sub_self]

theorem theta_pow_residue (k : ℕ) :
    mapRingHom K ρ (theta p K k ^ p) = 0 := by
  rw [map_pow]
  apply aug_pow_zero
  rw [mem_aug, ← push_change, mem_aug.mp (theta_mem p K k), map_zero]

theorem witt_dvd_iff (x : O) : (p : O) ∣ x ↔ ρ x = 0 := by
  constructor
  · rintro ⟨a, rfl⟩
    rw [map_mul, map_natCast, CharP.cast_eq_zero K p, zero_mul]
  · intro hx
    by_cases hx0 : x = 0
    · rw [hx0]
      exact dvd_zero _
    obtain ⟨m, b, hb⟩ := WittVector.exists_eq_pow_p_mul' x hx0
    cases m with
    | zero =>
      rw [hb, pow_zero, one_mul] at hx
      exact ((b.isUnit.map ρ).ne_zero hx).elim
    | succ m => exact ⟨(p : O)^m * b, by rw [hb, pow_succ', mul_assoc]⟩

/-- A single nonzero carry coefficient works at every position, including
the return from the last digit to the first. -/
def carry (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Fintype K] : WittVector p K :=
  (theta p K 1 ^ p).coeff 1

theorem carry_residue : ρ (carry p K) = 0 := by
  rw [carry, ← coeff_mapRingHom, theta_pow_residue, coeff_zero]
  rfl

theorem p_dvd_carry : (p : O) ∣ carry p K :=
  (witt_dvd_iff _).mpr carry_residue

omit [CharP K p] in
theorem first_carry : theta p K 1 ^ p = carry p K • theta p K p := by
  refine eigen_eq ((aug O K).pow_mem_of_mem (theta_mem p K 1) p hp.out.pos) ?_
  intro a ha
  rw [map_pow, eigen_unit _ ha, pow_one, smul_pow]

theorem carry_ne_zero : carry p K ≠ 0 := by
  intro h
  exact theta_pow_ne_zero (p := p) (K := K) 1 p (by rw [first_carry, h, zero_smul])

theorem inverse_frobenius (k : ℕ) :
    push O (frobeniusEquiv K p).symm.toAddMonoidHom (theta p K k) =
      theta p K (p*k) := by
  rw [theta, theta, map_sum]
  refine Fintype.sum_equiv (frobeniusEquiv K p).symm.toEquiv _ _ ?_
  intro t
  let e := frobeniusEquiv K p
  change push O e.symm.toAddMonoidHom _ =
    (χ ((e.symm t)⁻¹)) ^ (p*k) • step O (e.symm t)
  rw [push_scale, push_step, pow_mul, ← map_pow χ _ p]
  have h : (e.symm t)⁻¹ ^ p = t⁻¹ := by
    rw [inv_pow]
    exact congrArg Inv.inv (e.apply_symm_apply t)
  rw [h]
  rfl

theorem theta_carry (j : ℕ) :
    theta p K (p^j) ^ p = carry p K • theta p K (p^(j+1)) := by
  induction j with
  | zero => simpa using (first_carry (p := p) (K := K))
  | succ j ih =>
    have h := congrArg (push O (frobeniusEquiv K p).symm.toAddMonoidHom) ih
    rw [map_pow, inverse_frobenius, push_scale, inverse_frobenius, ← pow_succ',
      ← pow_succ'] at h
    exact h

omit [CharP K p] in
theorem theta_card : theta p K (Fintype.card K) = theta p K 1 := by
  simp only [theta, ← map_pow, FiniteField.pow_card, pow_one]

end PhasePrices.Witt
