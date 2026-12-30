module

public import PriceWitt.Frobenius

/-! Comparing products with the same multiplicative character and different lengths. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Witt

open PhasePrices.Polar AddMonoidAlgebra Finset

variable {p : ℕ} [hp : Fact p.Prime]
variable {K : Type*} [Field K] [Fintype K] [CharP K p]

local notation "O" => WittVector p K
local notation "χ" => WittVector.teichmuller p
local notation "ρ" => WittVector.constantCoeff (p := p) (R := K)

/-- Compare powers as functions, retaining the distinction between zero
and the positive trivial character. -/
def ExponentsEq (K : Type*) [Field K] (n m : ℕ) : Prop :=
  ∀ z : K, z ^ n = z ^ m

/-- An exact certificate for an unordered collection of Frobenius letters.
The auxiliary exponent is the number of times one must split a position
to get back to position zero without going around the circle. -/
def HasWeight (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Fintype K]
    (n d : ℕ) (x : Table (WittVector p K) K) : Prop :=
  ∃ h : ℕ, n = d + (p-1) * h ∧
    carry p K ^ h • x = theta p K 1 ^ n

variable {n m d e : ℕ} {x y : Table (WittVector p K) K}

omit [CharP K p] in
theorem HasWeight.one : HasWeight p K 0 0 1 := ⟨0, by simp, by simp⟩

omit [CharP K p] in
theorem HasWeight.mul (hx : HasWeight p K n d x) (hy : HasWeight p K m e y) :
    HasWeight p K (n+m) (d+e) (x*y) := by
  obtain ⟨a, ha, h⟩ := hx
  obtain ⟨b, hb, g⟩ := hy
  refine ⟨a+b, by rw [ha, hb, mul_add]; omega, ?_⟩
  rw [pow_add, pow_add, ← h, ← g, smul_mul_assoc, mul_smul_comm, mul_smul]

omit [CharP K p] in
theorem HasWeight.pow (hx : HasWeight p K n d x) (b : ℕ) :
    HasWeight p K (n*b) (d*b) (x^b) := by
  obtain ⟨a, ha, h⟩ := hx
  refine ⟨a*b, by rw [ha, add_mul, mul_assoc], ?_⟩
  rw [pow_mul, pow_mul, ← h, smul_pow]

omit [CharP K p] in
theorem HasWeight.prod {ι : Type*} {s : Finset ι} {f : ι → Table O K} {n d : ι → ℕ}
    (h : ∀ i ∈ s, HasWeight p K (n i) (d i) (f i)) :
    HasWeight p K (∑ i ∈ s, n i) (∑ i ∈ s, d i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (HasWeight.one (p := p) (K := K))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem atom_weight (j : ℕ) : HasWeight p K (p^j) 1 (theta p K (p^j)) := by
  induction j with
  | zero => exact ⟨0, by simp, by simp⟩
  | succ j ih =>
    obtain ⟨a, ha, h⟩ := ih.pow p
    rw [one_mul, ← pow_succ] at ha
    rw [← pow_succ, theta_carry, smul_smul, ← pow_succ] at h
    refine ⟨a+1, ?_, h⟩
    have hp1 := hp.out.pos
    rw [mul_add, mul_one]
    omega

theorem HasWeight.ne_zero (hx : HasWeight p K n d x) : x ≠ 0 := by
  obtain ⟨a, _, h⟩ := hx
  intro hx
  exact theta_pow_ne_zero (p := p) (K := K) 1 n (by rw [← h, hx, smul_zero])

omit [Fact p.Prime] [CharP K p] in
private theorem increment_of_le (h : ExponentsEq K n m) (hl : n ≤ m) :
    ∃ b : ℕ, m = n + (Fintype.card K - 1) * b := by
  suffices Fintype.card K - 1 ∣ m-n by
    obtain ⟨b, hb⟩ := this
    exact ⟨b, by omega⟩
  rw [← FiniteField.forall_pow_eq_one_iff]
  intro t
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one, pow_sub₀ _ t.ne_zero hl, ← h t,
    mul_inv_cancel₀ (pow_ne_zero _ t.ne_zero)]

omit [Fact p.Prime] [CharP K p] in
theorem ExponentsEq.common (h : ExponentsEq K n m) :
    ∃ u v : ℕ, n + (Fintype.card K - 1) * u = m + (Fintype.card K - 1) * v := by
  rcases le_total n m with hl | hl
  · obtain ⟨b, hb⟩ := increment_of_le h hl
    exact ⟨b, 0, by simpa using hb.symm⟩
  · obtain ⟨b, hb⟩ := increment_of_le (K := K) (fun z => (h z).symm) hl
    exact ⟨0, b, by simpa using hb⟩

omit [Fact p.Prime] [CharP K p] [Fintype K] in
theorem ExponentsEq.zero (h : ExponentsEq K n m) : n = 0 ↔ m = 0 := by
  have hz := h 0
  constructor
  · rintro rfl
    by_contra hm
    rw [pow_zero, zero_pow hm] at hz
    exact one_ne_zero hz
  · rintro rfl
    by_contra hn
    rw [pow_zero, zero_pow hn] at hz
    exact zero_ne_one hz

theorem HasWeight.period {a : ℕ} (ha : Fintype.card K = p^a)
    (hx : HasWeight p K n d x) (hn : n ≠ 0) (b : ℕ) :
    HasWeight p K (n + (Fintype.card K - 1)*b) d x := by
  obtain ⟨v, hv, h⟩ := atom_weight (p := p) (K := K) a
  rw [← ha] at hv h
  rw [theta_card] at h
  have hv' : Fintype.card K - 1 = (p-1)*v := by omega
  induction b with
  | zero => simpa using hx
  | succ b ih =>
    obtain ⟨u, hu, g⟩ := ih
    refine ⟨v+u, ?_, ?_⟩
    · rw [Nat.mul_succ, mul_add (p-1), ← hv']
      omega
    · rw [pow_add, mul_smul, g, Nat.mul_succ, ← add_assoc]
      have hn' : ∃ l, n + (Fintype.card K - 1)*b = l + 1 :=
        ⟨n + (Fintype.card K - 1)*b - 1, by omega⟩
      obtain ⟨l, hl⟩ := hn'
      rw [hl, pow_succ', ← smul_mul_assoc, h, ← pow_add]
      congr 1
      omega

private theorem HasWeight.compare_equal (hx : HasWeight p K n d x)
    (hy : HasWeight p K n e y) (h : d ≤ e) :
    ∃ t : ℕ, e = d + (p-1)*t ∧ y = carry p K ^ t • x := by
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨b, hb, hyb⟩ := hy
  have hba : b ≤ a :=
    Nat.le_of_mul_le_mul_left (by omega : (p-1)*b ≤ (p-1)*a)
      (Nat.sub_pos_of_lt hp.out.one_lt)
  obtain ⟨t, he⟩ := Nat.exists_eq_add_of_le hba
  refine ⟨t, ?_, ?_⟩
  · rw [he, mul_add] at ha
    omega
  apply smul_right_injective _ (pow_ne_zero b (carry_ne_zero (p := p) (K := K)))
  dsimp only
  rw [hyb, smul_smul, ← pow_add, ← he, hxa]

/-- For fixed character, length differences are precisely integral carry steps. -/
theorem HasWeight.compare {a : ℕ} (ha : Fintype.card K = p^a)
    (hx : HasWeight p K n d x) (hy : HasWeight p K m e y)
    (hs : ExponentsEq K n m) (h : d ≤ e) :
    ∃ t : ℕ, e = d + (p-1)*t ∧ y = carry p K ^ t • x := by
  by_cases hn : n = 0
  · have hm := hs.zero.mp hn
    rw [hn] at hx
    rw [hm] at hy
    exact hx.compare_equal hy h
  have hm := mt hs.zero.mpr hn
  obtain ⟨u, v, huv⟩ := hs.common
  have hxu := HasWeight.period ha hx hn u
  rw [huv] at hxu
  exact hxu.compare_equal (HasWeight.period ha hy hm v) h

theorem HasWeight.eq {a : ℕ} (ha : Fintype.card K = p^a)
    (hx : HasWeight p K n d x) (hy : HasWeight p K m d y)
    (hs : ExponentsEq K n m) : x = y := by
  obtain ⟨t, ht, he⟩ := HasWeight.compare ha hx hy hs le_rfl
  have hp1 := hp.out.one_lt
  have ht0 : (p-1)*t = 0 := by omega
  have ht' := (mul_eq_zero.mp ht0).resolve_left (by omega)
  simpa [ht'] using he.symm

theorem atoms_weight {ι : Type*} [Fintype ι] (f : ι → ℕ) :
    HasWeight p K (∑ i, p ^ f i) (Fintype.card ι) (∏ i, theta p K (p ^ f i)) := by
  simpa using HasWeight.prod (s := univ) (n := fun i => p ^ f i)
    (d := fun _ => 1) (f := fun i => theta p K (p ^ f i))
    (fun i _ => atom_weight _)

/-- Equal-length products agree exactly, even for different factorizations. -/
theorem atoms_eq {a : ℕ} (ha : Fintype.card K = p^a)
    {ι κ : Type*} [Fintype ι] [Fintype κ] (f : ι → ℕ) (g : κ → ℕ)
    (hlen : Fintype.card ι = Fintype.card κ)
    (he : ExponentsEq K (∑ i, p ^ f i) (∑ j, p ^ g j)) :
    (∏ i, theta p K (p ^ f i)) = ∏ j, theta p K (p ^ g j) := by
  have hf := atoms_weight (p := p) (K := K) f
  rw [hlen] at hf
  exact HasWeight.eq ha hf (atoms_weight g) he

theorem atoms_ne_zero {ι : Type*} [Fintype ι] (f : ι → ℕ) :
    (∏ i, theta p K (p ^ f i)) ≠ 0 :=
  (atoms_weight f).ne_zero

end PhasePrices.Witt
