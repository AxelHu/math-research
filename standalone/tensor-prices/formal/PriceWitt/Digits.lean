module

public import PriceWitt.Weights

/-! Canonical base-p monomials, factorial residues and integral point expansions. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Witt

open PhasePrices.Polar AddMonoidAlgebra Finset

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [Fintype K] [CharP K p]

local notation "O" => WittVector p K
local notation "χ" => WittVector.teichmuller p
local notation "ρ" => WittVector.constantCoeff (p := p) (R := K)

/-- Number of letters in the canonical expansion, with zero represented by no letters. -/
def digitWeight (p a n : ℕ) : ℕ :=
  ∑ j ∈ range a, n / p ^ j % p

/-- The factor in the leading coefficient after using normalized characters. -/
def digitFactorial (p a n : ℕ) : ℕ :=
  ∏ j ∈ range a, (n / p ^ j % p).factorial

/-- The product uses the unnormalized generators, starting at position s. -/
def monomial (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Fintype K] (s a n : ℕ) :
    Table (WittVector p K) K :=
  ∏ j ∈ range a, theta p K (p^(s+j)) ^ (n / p ^ j % p)

def normalizer (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Fintype K] [CharP K p] :
    WittVector p K :=
  ↑(card_sub_one_unit (p := p) (K := K)).unit⁻¹

theorem normalizer_mul :
    normalizer p K * ((Fintype.card K - 1 : ℕ) : O) = 1 :=
  (card_sub_one_unit (p := p) (K := K)).unit.inv_val

theorem normalizer_residue : ρ (normalizer p K) = -1 := by
  have h := congrArg ρ (normalizer_mul (p := p) (K := K))
  rw [map_mul, map_natCast, Nat.cast_sub Fintype.card_pos, Nat.cast_card_eq_zero,
    Nat.cast_one, zero_sub, mul_neg_one, map_one] at h
  exact neg_eq_iff_eq_neg.mp h

/-- The normalized basis letter, including the constant of weight zero. -/
def letter (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Fintype K] [CharP K p]
    (n : ℕ) : Table (WittVector p K) K :=
  if n = 0 then 1 else normalizer p K • theta p K n

@[simp] theorem letter_zero : letter p K 0 = 1 := rfl

theorem letter_of_pos {n : ℕ} (h : 0 < n) :
    letter p K n = normalizer p K • theta p K n := by
  simp [letter, h.ne']

theorem pt_expansion (t : K) :
    pt O t = ∑ i ∈ range (Fintype.card K), (χ t) ^ i • letter p K i := by
  let q := Fintype.card K
  have hq : q - 1 + 1 = q := Nat.sub_add_cancel Fintype.card_pos
  rw [show Fintype.card K = q - 1 + 1 from hq.symm, Finset.sum_range_succ']
  simp only [letter_of_pos (Nat.succ_pos _), letter_zero, pow_zero, one_smul]
  simp_rw [smul_comm _ (normalizer p K)]
  rw [← Finset.smul_sum]
  unfold q
  rw [step_fourier, smul_smul, normalizer_mul, one_smul, step, sub_add_cancel]

/-- Multiplication of normalized letters. The scalar is reduced to its constant
coefficient only after multiplication in the integral group ring. -/
theorem letter_mul {i j : ℕ} (hq : i+j < Fintype.card K) :
    ∃ c : O, ρ c = ((i+j).choose i : K) ∧
      letter p K i * letter p K j = c • letter p K (i+j) := by
  by_cases hi : i = 0
  · exact ⟨1, by simp [hi], by simp [hi]⟩
  by_cases hj : j = 0
  · exact ⟨1, by simp [hj], by simp [hj]⟩
  refine ⟨normalizer p K * jacobi p K i j, ?_, ?_⟩
  · rw [map_mul, normalizer_residue, jacobi_residue (by omega) (by omega) hq,
      neg_mul_neg, one_mul]
  rw [letter_of_pos (by omega : 0 < i), letter_of_pos (by omega : 0 < j),
    letter_of_pos (by omega : 0 < i+j), smul_mul_assoc, mul_smul_comm, theta_mul]
  rw [smul_smul, smul_smul, smul_smul]
  congr 1
  ring

/-- A product with a fixed length and total weight, including its residue
relative to the normalized basis. -/
def Certified (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Fintype K] [CharP K p]
    (n d : ℕ) (x : Table (WittVector p K) K) (r : K) : Prop :=
  HasWeight p K n d x ∧ ∃ c : WittVector p K, WittVector.constantCoeff c = r ∧ x = c • letter p K n

theorem Certified.one : Certified p K 0 0 1 1 :=
  ⟨HasWeight.one, 1, by simp, by simp⟩

theorem Certified.atom (j : ℕ) :
    Certified p K (p^j) 1 (theta p K (p^j)) (-1) := by
  refine ⟨atom_weight _, ((Fintype.card K - 1 : ℕ) : O), ?_, ?_⟩
  · rw [map_natCast, Nat.cast_sub Fintype.card_pos, Nat.cast_card_eq_zero,
      Nat.cast_one, zero_sub]
  rw [letter_of_pos (pow_pos hp.out.pos j), smul_smul, mul_comm, normalizer_mul, one_smul]

theorem Certified.mul {n m d e : ℕ} {x y : Table O K} {r s : K}
    (hx : Certified p K n d x r) (hy : Certified p K m e y s)
    (hq : n+m < Fintype.card K) :
    Certified p K (n+m) (d+e) (x*y) (r * s * ((n+m).choose n : K)) := by
  obtain ⟨hx, a, ha, hax⟩ := hx
  obtain ⟨hy, b, hb, hby⟩ := hy
  obtain ⟨c, hc, h⟩ := letter_mul (p := p) hq
  refine ⟨hx.mul hy, a*b*c, by rw [map_mul, map_mul, ha, hb, hc], ?_⟩
  rw [hax, hby, smul_mul_assoc, mul_smul_comm, h, smul_smul, smul_smul]

theorem Certified.repeat_atom (j n : ℕ) (hq : p^j * n < Fintype.card K) :
    Certified p K (p^j*n) n (theta p K (p^j) ^ n) ((-1)^n * n.factorial) := by
  induction n with
  | zero => simpa using (Certified.one (p := p) (K := K))
  | succ n ih =>
    rw [Nat.mul_succ, add_comm] at hq
    have h := (Certified.atom j).mul (ih (by omega)) hq
    have hchoose : ((p^j+p^j*n).choose (p^j) : K) = (↑(n+1) : K) := by
      have hc := (CharP.natCast_eq_natCast K p).mpr
        (Choose.choose_pow_mul_pow_mul_modEq_choose_nat (p := p) (k := j) (a := n+1) (b := 1))
      rw [Nat.mul_succ, add_comm, mul_one, Nat.choose_one_right] at hc
      exact hc
    rw [hchoose, add_comm (p ^ j), ← Nat.mul_succ, add_comm 1, ← pow_succ'] at h
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ' (-1 : K)]
    convert h using 1
    ring

theorem digitWeight_succ (p a n : ℕ) :
    digitWeight p (a+1) n = n % p + digitWeight p a (n/p) := by
  rw [digitWeight, Finset.sum_range_succ', digitWeight, add_comm]
  simp only [pow_zero, Nat.div_one, pow_succ', Nat.div_div_eq_div_mul]

theorem digitFactorial_succ (p a n : ℕ) :
    digitFactorial p (a+1) n = (n % p).factorial * digitFactorial p a (n/p) := by
  rw [digitFactorial, Finset.prod_range_succ', digitFactorial, mul_comm]
  simp only [pow_zero, Nat.div_one, pow_succ', Nat.div_div_eq_div_mul]

omit [CharP K p] in
theorem monomial_succ (s a n : ℕ) :
    monomial p K s (a+1) n = theta p K (p^s) ^ (n % p) * monomial p K (s+1) a (n/p) := by
  rw [monomial, Finset.prod_range_succ', monomial, mul_comm]
  simp only [pow_zero, Nat.div_one, add_zero, pow_succ' p, Nat.div_div_eq_div_mul,
    ← add_assoc, add_right_comm s 1]

omit [Fintype K] in
private theorem separate_low_digit (s n : ℕ) :
    ((p^s*n).choose (p^s*(n%p)) : K) = 1 := by
  have h := Choose.choose_pow_mul_pow_mul_modEq_choose_nat (p := p) (k := s)
    (a := n) (b := n%p)
  have g := h.trans Choose.choose_modEq_choose_mod_mul_choose_div_nat
  rw [Nat.mod_eq_of_lt (Nat.mod_lt n hp.out.pos), Nat.choose_self,
    Nat.div_eq_of_lt (Nat.mod_lt n hp.out.pos), Nat.choose_zero_right, one_mul] at g
  simpa using (CharP.natCast_eq_natCast K p).mpr g

/-- A digit monomial is a unit times the normalized letter. Its leading
coefficient includes one minus sign for each unnormalized factor. -/
theorem monomial_certified (s a n : ℕ) (hn : n < p^a)
    (hq : p^s*n < Fintype.card K) :
    Certified p K (p^s*n) (digitWeight p a n) (monomial p K s a n)
      ((-1) ^ digitWeight p a n * (digitFactorial p a n : K)) := by
  induction a generalizing n s with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hn
    simpa [hn, digitWeight, digitFactorial, monomial] using
      (Certified.one (p := p) (K := K))
  | succ a ih =>
    have he : p^s*(n%p) + p^(s+1)*(n/p) = p^s*n := by
      rw [pow_succ, mul_assoc, ← mul_add, Nat.mod_add_div]
    have h := (Certified.repeat_atom (p := p) (K := K) s (n%p) (by omega)).mul
      (ih (s+1) (n/p) (by rw [Nat.div_lt_iff_lt_mul hp.out.pos, ← pow_succ]; exact hn)
        (by omega)) (by omega)
    rw [he, separate_low_digit, mul_one] at h
    rw [monomial_succ, digitWeight_succ, digitFactorial_succ, pow_add, Nat.cast_mul]
    convert h using 1
    ring

omit [Fintype K] hp in
private theorem factorial_cast_ne_zero (n : ℕ) (hn : n < p) : (n.factorial : K) ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    apply mul_ne_zero _ (ih (by omega))
    rw [ne_eq, CharP.cast_eq_zero_iff K p]
    exact fun h => Nat.not_le_of_gt hn (Nat.le_of_dvd (Nat.succ_pos n) h)

omit [Fintype K] in
theorem digitFactorial_ne_zero (a n : ℕ) : (digitFactorial p a n : K) ≠ 0 := by
  induction a generalizing n with
  | zero => simp [digitFactorial]
  | succ a ih =>
    rw [digitFactorial_succ, Nat.cast_mul]
    exact mul_ne_zero (factorial_cast_ne_zero _ (Nat.mod_lt _ hp.out.pos)) (ih _)

theorem canonical_weight {a : ℕ} (ha : Fintype.card K = p ^ a)
    {n : ℕ} (hn : n < Fintype.card K) :
    HasWeight p K n (digitWeight p a n) (monomial p K 0 a n) := by
  simpa using (monomial_certified (K := K) 0 a n (by rwa [← ha]) (by simpa using hn)).1

theorem canonical_letter {a : ℕ} (ha : Fintype.card K = p ^ a)
    {n : ℕ} (hn : n < Fintype.card K) :
    ∃ c : O, ρ c = (-1) ^ digitWeight p a n * (digitFactorial p a n : K)⁻¹ ∧
      letter p K n = c • monomial p K 0 a n := by
  have h := (monomial_certified (K := K) 0 a n (by rwa [← ha]) (by simpa using hn)).2
  rw [pow_zero, one_mul] at h
  obtain ⟨c, hc, he⟩ := h
  have hu : IsUnit c := by
    apply WittVector.isUnit_of_coeff_zero_ne_zero
    rw [← WittVector.constantCoeff_apply, hc]
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (digitFactorial_ne_zero _ _)
  obtain ⟨b, hb⟩ := hu.exists_left_inv
  refine ⟨b, ?_, by rw [he, smul_smul, hb, one_smul]⟩
  have hbc := congrArg ρ hb
  rw [map_mul, map_one, hc] at hbc
  apply mul_right_cancel₀
    (mul_ne_zero (pow_ne_zero (digitWeight p a n) (neg_ne_zero.mpr (one_ne_zero : (1 : K) ≠ 0)))
      (digitFactorial_ne_zero (p := p) a n))
  rw [hbc, mul_mul_mul_comm, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul,
    inv_mul_cancel₀ (digitFactorial_ne_zero _ _)]

@[simp] theorem digitFactorial_zero (p a : ℕ) : digitFactorial p a 0 = 1 := by
  simp [digitFactorial]

theorem digitFactorial_atom (a j : ℕ) : digitFactorial p a (p^j) = 1 := by
  induction a generalizing j with
  | zero => simp [digitFactorial]
  | succ a ih =>
    rw [digitFactorial_succ]
    cases j with
    | zero =>
      rw [pow_zero, Nat.mod_eq_of_lt hp.out.one_lt, Nat.div_eq_of_lt hp.out.one_lt,
        digitFactorial_zero]
      rfl
    | succ j =>
      rw [pow_succ', Nat.mul_mod_right, Nat.mul_div_cancel_left _ hp.out.pos, ih]
      rfl

end PhasePrices.Witt
