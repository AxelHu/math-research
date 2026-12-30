import PrimeObstruction.Ray

/-! # Linear coefficients of the shifted binary monomials -/

namespace PrimeObstruction

open Finset
variable {p : ℕ} [Fact p.Prime]

lemma inv_power (hp : 2 < p) (i : ℕ) (hi : i ≤ p) :
    -(∑ z : ZMod p, z⁻¹ * z^i) = (if i = 1 then 1 else 0) + (if i = p then 1 else 0) := by
  by_cases h₀ : i = 0
  · simp [h₀, sum_field_inv hp, show 0 ≠ p by omega]
  by_cases h₁ : i = 1
  · have e : ∀ z : ZMod p, z⁻¹ * z^1 = z^(p-1) := by
      intro z
      by_cases hz : z = 0
      · simp [hz, zero_pow (show p-1 ≠ 0 by omega)]
      · simp [ZMod.pow_card_sub_one_eq_one hz, hz]
    simp only [h₁, e, show 1 ≠ p by omega, sum_top, neg_neg, if_false, if_true, add_zero]
  have e : ∀ z : ZMod p, z⁻¹ * z^i = z^(i-1) := by
    intro z
    by_cases hz : z = 0
    · simp [hz, zero_pow (show i-1 ≠ 0 by omega)]
    have he : z^i = z*z^(i-1) := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ i)]
    rw [he, inv_mul_cancel_left₀ hz]
  simp only [e, if_neg h₁, zero_add]
  by_cases ht : i = p
  · simp [ht, sum_top]
  rw [if_neg ht, sum_low _ (by omega), neg_zero]

lemma inv_power_split (hp : 2 < p) (i j k l : ℕ) (he : i+j=p)
    (hk : k ≤ i) (hl : l ≤ j) :
    -(∑ z : ZMod p, z⁻¹ * z^(k+l)) =
      (if k = 1 then if l = 0 then 1 else 0 else 0) +
      (if k = 0 then if l = 1 then 1 else 0 else 0) +
      (if k = i then if l = j then 1 else 0 else 0) := by
  rw [inv_power hp _ (by omega)]
  split_ifs <;> first | omega | rfl | ring

private def binTerm (a x : ZMod p) (i k : ℕ) : ZMod p :=
  a^k * x^(i-k) * i.choose k

private lemma shift_pow (x a z : ZMod p) (i : ℕ) :
    (x + z*a)^i = ∑ k ∈ range (i+1), z^k * binTerm a x i k := by
  rw [add_comm x, add_pow]
  refine sum_congr rfl fun k _ => ?_
  simp [binTerm, mul_pow, mul_assoc]

lemma detect_monomial (hp : 2 < p) (x y a b : ZMod p)
    (i j : ℕ) (hi : 0 < i) (hj : 0 < j) (he : i+j=p) :
    -(∑ z : ZMod p, z⁻¹ * ((x+z*a)^i * (y+z*b)^j)) =
      i * a * x^(i-1) * y^j + j * b * x^i * y^(j-1) + a^i*b^j := by
  let f := binTerm a x i
  let g := binTerm b y j
  have e : ∀ z : ZMod p, z⁻¹ * ((x+z*a)^i * (y+z*b)^j) =
      ∑ k ∈ range (i+1), ∑ l ∈ range (j+1), z⁻¹ * z^(k+l) * (f k*g l) := by
    intro z
    rw [shift_pow, shift_pow, sum_mul, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    dsimp [f,g]
    rw [pow_add]
    ring
  simp only [e]
  rw [sum_comm, ← sum_neg_distrib]
  calc
    _ = ∑ k ∈ range (i+1), ∑ l ∈ range (j+1),
        ((if k = 1 then if l = 0 then 1 else 0 else 0) +
        (if k = 0 then if l = 1 then 1 else 0 else 0) +
        (if k = i then if l = j then 1 else 0 else 0)) * (f k*g l) := by
      refine sum_congr rfl fun k hk => ?_
      rw [sum_comm, ← sum_neg_distrib]
      refine sum_congr rfl fun l hl => ?_
      rw [← sum_mul, ← neg_mul, inv_power_split hp _ _ _ _ he
        (Nat.le_of_lt_succ (mem_range.mp hk)) (Nat.le_of_lt_succ (mem_range.mp hl))]
    _ = _ := by
      simp [add_mul, ite_mul, sum_add_distrib, hi, hj, f, g, binTerm]
      ring


def mon (p i : ℕ) : Values p := fun x => x.1^i * x.2^(p-1-i)
def test (p j : ℕ) : Values p := fun x => x.1^j * x.2^(p-j)
def first (p : ℕ) : Values p := fun x => x.1

def standard (w : Point p) (j : ℕ) : Values p :=
  (j : ZMod p) • (w.1 • mon p (j-1) - w.2 • mon p j)

/-- The last term occurs because z^p and z define the same function on the prime field. -/
lemma rayD_test (hp : 2 < p) (w : Point p) {j : ℕ} (hj : j ∈ Ico 1 p) :
    rayD w (test p j) = standard w j + test p j w • (1 : Values p) := by
  have ⟨ha,hb⟩ := mem_Ico.mp hj
  funext x
  simp only [rayD, Pi.neg_apply, sum_apply, Pi.smul_apply, smul_eq_mul, shift, test,
    Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, standard, mon,
    Pi.add_apply, Pi.sub_apply, Pi.one_apply]
  rw [detect_monomial hp x.1 x.2 w.1 w.2 j (p-j) ha (by omega) (by omega),
    Nat.cast_sub hb.le, ZMod.natCast_self, show p-1-(j-1) = p-j by omega,
    show p-j-1 = p-1-j by omega]
  ring

lemma rayD_first (hp : 2 < p) (w : Point p) :
    rayD w (first p) = w.1 • (1 : Values p) := by
  funext x
  have h : -(∑ z : ZMod p, z⁻¹ * z) = 1 := by
    simpa [show 1 ≠ p by omega] using (inv_power hp 1 (by omega))
  simp only [rayD, Pi.neg_apply, sum_apply, Pi.smul_apply, smul_eq_mul, shift, first,
    Prod.fst_add, Prod.smul_fst, Pi.one_apply, mul_add, sum_add_distrib,
    ← mul_assoc, ← sum_mul, sum_field_inv hp, zero_mul, zero_add, ← neg_mul, h,
    one_mul, mul_one]

end PrimeObstruction
