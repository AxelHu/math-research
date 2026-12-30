module

public import PriceWitt.Digits

/-! One cyclic carry is exactly one factor of the residue characteristic. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Witt

open PhasePrices.Polar AddMonoidAlgebra Finset

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [Fintype K] [CharP K p]

local notation "O" => WittVector p K
local notation "χ" => WittVector.teichmuller p
local notation "ρ" => WittVector.constantCoeff (p := p) (R := K)

theorem top_digitWeight (a : ℕ) : digitWeight p a (p^a-1) = (p-1)*a := by
  induction a with
  | zero => simp [digitWeight]
  | succ a ih =>
    have he : p^(a+1)-1 = (p-1)+p*(p^a-1) := by
      rw [pow_succ', Nat.mul_sub_left_distrib, mul_one]
      have hp' := hp.out.pos
      have hpp := Nat.le_mul_of_pos_right p (pow_pos hp.out.pos a)
      omega
    have ht : p-1 < p := Nat.sub_lt hp.out.pos (by decide)
    rw [he, digitWeight_succ, Nat.add_mul_div_left _ _ hp.out.pos, Nat.div_eq_of_lt ht,
      zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht, ih, Nat.mul_succ, add_comm]

omit [CharP K p] in
theorem theta_top : theta p K (Fintype.card K-1) = -weight O K := by
  rw [theta, ← sum_step]
  apply sum_congr rfl
  intro x _
  by_cases h : x = 0
  · simp [h, step]
  rw [← map_pow, FiniteField.pow_card_sub_one_eq_one _ (inv_ne_zero h), map_one, one_smul]


theorem monomial_unit {a m : ℕ} (ha : Fintype.card K = p^a)
    (hm : 0 < m) (hq : m < Fintype.card K) :
    ∃ u : Oˣ, monomial p K 0 a m = (u : O) • theta p K m := by
  obtain ⟨b,hb,he⟩ := (monomial_certified (p := p) (K := K) 0 a m
    (by rwa [← ha]) (by simpa using hq)).2
  have hu : IsUnit b := by
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    rw [← WittVector.constantCoeff_apply, hb]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (digitFactorial_ne_zero _ _)
  have hv : IsUnit (normalizer p K) :=
    IsUnit.of_mul_eq_one _ (normalizer_mul (p := p) (K := K))
  rw [pow_zero, one_mul, letter_of_pos hm, smul_smul] at he
  let w := (hu.mul hv).unit
  change monomial p K 0 a m = (w : O) • theta p K m at he
  exact ⟨w, he⟩

private theorem top_monomial {a : ℕ} (ha : Fintype.card K = p^a) :
    ∃ u : O, IsUnit u ∧ monomial p K 0 a (Fintype.card K-1) = u • weight O K := by
  obtain ⟨b,hb⟩ := monomial_unit ha (Nat.sub_pos_of_lt Fintype.one_lt_card)
    (Nat.sub_lt Fintype.card_pos (by decide))
  rw [theta_top, smul_neg, ← neg_smul] at hb
  exact ⟨_, b.isUnit.neg, hb⟩

/-- Compare a full digit monomial in two ways. Its length is a(p-1).
After appending one atom it contributes a carries. On the other hand it
is a unit times the top character, acting by the field size on augmentation. -/
theorem carry_unit : ∃ u : Oˣ, carry p K = (p : O) * u := by
  obtain ⟨a, _, ha⟩ := FiniteField.card K p
  obtain ⟨b,hb,he⟩ := top_monomial ha
  have hw := canonical_weight ha (Nat.sub_lt Fintype.card_pos (by decide) :
    Fintype.card K-1 < Fintype.card K)
  have h := (atom_weight (p := p) (K := K) 0).mul hw
  rw [pow_zero, show 1+(Fintype.card K-1)=Fintype.card K from Nat.add_sub_of_le Fintype.card_pos, he, mul_smul_comm,
    show digitWeight p a (Fintype.card K-1) = (p-1)*a.val from by rw [ha, top_digitWeight]] at h
  have ht := atom_weight (p := p) (K := K) a
  rw [← ha, theta_card] at ht
  obtain ⟨t,ht,ht'⟩ := HasWeight.compare ha ht h (fun _ => rfl) (Nat.le_add_right _ _)
  have hat : a.val = t := Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.out.one_lt)
    (Nat.add_left_cancel ht)
  have hz := mul_weight (theta_mem p K 1) 1
  rw [pow_one, pow_one, ← Nat.cast_smul_eq_nsmul O] at hz
  rw [hz, smul_smul, ← hat] at ht'
  have hscalar := smul_left_injective O (theta_ne_zero p K 1) ht'
  obtain ⟨v, hv⟩ := p_dvd_carry (p := p) (K := K)
  change b * (Fintype.card K : O) = carry p K ^ a.val at hscalar
  rw [ha, Nat.cast_pow, hv, mul_pow, mul_comm b] at hscalar
  have hbv := mul_left_cancel₀ (pow_ne_zero _ (witt_natCast_ne_zero hp.out.pos)) hscalar
  have hu : IsUnit v := by
    rw [hbv, ← Nat.succ_pred_eq_of_pos a.pos, pow_succ] at hb
    exact (IsUnit.mul_iff.mp hb).2
  exact ⟨hu.unit, hv⟩

/-- The group-ring version of the digit valuation. For all reduced positive
weights, even the top character, any product representing the same power
function has at least this many atoms. Each excess group of p-1 atoms
contributes exactly one factor p in the coefficient of the normalized line. -/
theorem HasWeight.valuation {a m n d : ℕ} (ha : Fintype.card K = p^a)
    {x : Table O K} (hx : HasWeight p K n d x) (hm : 0 < m)
    (hq : m < Fintype.card K) (hs : ExponentsEq K m n) :
    ∃ (t : ℕ) (u : Oˣ), d = digitWeight p a m + (p-1)*t ∧
      x = ((p : O)^t * u) • theta p K m := by
  have hy := canonical_weight ha hq
  obtain ⟨w,he⟩ := monomial_unit ha hm hq
  have hle : digitWeight p a m ≤ d := by
    by_contra! hlt
    obtain ⟨t,ht,h⟩ := HasWeight.compare ha hx hy (fun z => (hs z).symm) hlt.le
    have ht0 : t ≠ 0 := fun ht0 => by rw [ht0, mul_zero] at ht; omega
    have hh := congrArg (fun z : Table O K => ρ (z.coeff 1)) (he.symm.trans h)
    simp only [coeff_smul, _root_.smul_apply, smul_eq_mul, theta_coeff_one, mul_one,
      map_mul, map_pow, carry_residue, zero_pow ht0, zero_mul] at hh
    exact (w.isUnit.map ρ).ne_zero hh
  obtain ⟨t,ht,h⟩ := HasWeight.compare ha hy hx hs hle
  obtain ⟨u,hu⟩ := carry_unit (p := p) (K := K)
  refine ⟨t, u^t * w, ht, ?_⟩
  rw [h, he, smul_smul, hu, mul_pow, mul_assoc, Units.val_mul, Units.val_pow_eq_pow_val]

theorem HasWeight.shift {n d : ℕ} {x : Table O K} (hx : HasWeight p K n d x) :
    HasWeight p K (p*n) d (push O (frobeniusEquiv K p).symm.toAddMonoidHom x) := by
  obtain ⟨t,ht,he⟩ := hx
  have h := congrArg (push O (frobeniusEquiv K p).symm.toAddMonoidHom) he
  rw [push_scale, map_pow, inverse_frobenius, mul_one] at h
  refine ⟨n+t, ?_, ?_⟩
  · rw [mul_add, Nat.sub_one_mul]
    have hm := Nat.le_mul_of_pos_left n hp.out.pos
    omega
  rw [pow_add, mul_smul, h, pow_mul, first_carry, smul_pow]

/-- The p-th power of the unnormalized weight-m eigenvector has exactly
one p-factor for each of the digits counted with multiplicity. -/
theorem theta_pow_exact {a m : ℕ} (ha : Fintype.card K = p^a) (hm : 0 < m)
    (hq : m < Fintype.card K) :
    ∃ u : Oˣ, theta p K m ^ p = ((p : O)^digitWeight p a m * u) • theta p K (p*m) := by
  obtain ⟨w,hw⟩ := monomial_unit ha hm hq
  let d := digitWeight p a m
  have hy := canonical_weight ha hq
  have hx := hy.pow p
  rw [mul_comm m p, show digitWeight p a m * p = d + (p-1)*d from by
    change d * p = _
    rw [Nat.sub_one_mul, mul_comm]
    have h := Nat.le_mul_of_pos_left d hp.out.pos
    omega] at hx
  obtain ⟨t,ht,he⟩ := HasWeight.compare ha hy.shift hx (fun _ => rfl) (Nat.le_add_right _ _)
  have ht' : d = t := Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.out.one_lt)
    (Nat.add_left_cancel ht)
  obtain ⟨u,hu⟩ := carry_unit (p := p) (K := K)
  refine ⟨u^d * w * (w^p)⁻¹, ?_⟩
  rw [hw, smul_pow, push_scale, inverse_frobenius, smul_smul, hu, ← ht', mul_pow] at he
  apply smul_right_injective _ (pow_ne_zero p w.ne_zero)
  dsimp only
  rw [he, smul_smul, Units.val_mul, Units.val_mul, Units.val_pow_eq_pow_val,
    mul_comm ((w : O)^p), ← mul_assoc (_ : O) _ (↑(w^p)⁻¹ : O),
    mul_assoc _ (↑(w^p)⁻¹ : O), ← Units.val_pow_eq_pow_val w p, Units.inv_mul, mul_one,
    mul_assoc]

end PhasePrices.Witt
