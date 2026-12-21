import PhaseScales.NormRadius
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Short representations of split primes

The pigeonhole argument is applied to a square root of two modulo q.
The norm of the resulting pair is divisible by q, has absolute value
strictly less than twice q, and is nonzero over the integers.
-/

namespace PhaseScales

variable {a b : ℤ} {q h : ℕ}

theorem norm_bound (ha : a.natAbs ≤ h) (hb : b.natAbs ≤ h) :
    (a ^ 2 - 2 * b ^ 2).natAbs ≤ 2 * h ^ 2 := by
  have h₁ : a ^ 2 ≤ (h : ℤ) ^ 2 := by
    rw [← Int.natAbs_sq]
    exact_mod_cast Nat.pow_le_pow_left ha 2
  have h₂ : b ^ 2 ≤ (h : ℤ) ^ 2 := by
    rw [← Int.natAbs_sq]
    exact_mod_cast Nat.pow_le_pow_left hb 2
  have h₃ : |a ^ 2 - 2 * b ^ 2| ≤ 2 * (h : ℤ) ^ 2 := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (h : ℤ)]
  rw [← Int.natCast_natAbs] at h₃
  exact_mod_cast h₃

private theorem norm_nonzero (h : a ≠ 0 ∨ b ≠ 0) : a ^ 2 - 2 * b ^ 2 ≠ 0 := by
  have h₂ (n : ℤ) : 2 ≠ n * n := by
    by_cases h : n ≤ -2
    · nlinarith
    by_cases h' : 2 ≤ n
    · nlinarith
    have : n = -1 ∨ n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  intro hz
  have hn : (⟨a,b⟩ : OrderTwo).norm = 0 := by
    change a*a-2*b*b = 0
    simpa only [pow_two, mul_assoc] using hz
  have he := (Zsqrtd.norm_eq_zero h₂ _).mp hn
  rcases h with ha | hb
  · exact ha (congrArg Zsqrtd.re he)
  · exact hb (congrArg Zsqrtd.im he)

/-- Simultaneously bound the numerator and denominator without any
choice of representatives of the slope. -/
theorem short_lattice_point [Fact q.Prime] (r : ZMod q) :
    ∃ a b : ℤ, a.natAbs ≤ q.sqrt ∧ b.natAbs ≤ q.sqrt ∧
      (a ≠ 0 ∨ b ≠ 0) ∧ (a : ZMod q) = r * b := by
  let g : Fin (q.sqrt + 1) × Fin (q.sqrt + 1) → ZMod q :=
    fun x => (x.1.val : ZMod q) - r * x.2.val
  have hc : Fintype.card (ZMod q) <
      Fintype.card (Fin (q.sqrt + 1) × Fin (q.sqrt + 1)) := by
    simpa [Fintype.card_prod, ZMod.card, pow_two] using Nat.lt_succ_sqrt' q
  obtain ⟨⟨x,y⟩,⟨u,v⟩,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt g hc
  refine ⟨(x.val : ℤ) - u.val,(y.val : ℤ) - v.val,by omega,by omega,?_,?_⟩
  · by_contra! hz
    exact hne (Prod.ext (Fin.ext (by simp; omega)) (Fin.ext (by simp; omega)))
  · simp only [g] at he
    push_cast
    rw [sub_eq_iff_eq_add] at he
    rw [he]
    ring

theorem sqrt_sq_lt_prime (hq : q.Prime) : q.sqrt ^ 2 < q := by
  have h : q.sqrt ^ 2 ≤ q := by rw [pow_two]; exact Nat.le_sqrt.mp le_rfl
  apply lt_of_le_of_ne h
  intro he
  have hd : q.sqrt ∣ q := dvd_trans (dvd_pow_self q.sqrt (by decide : 2 ≠ 0)) (dvd_of_eq he)
  rcases (Nat.dvd_prime hq).mp hd with h₁ | hq'
  · rw [h₁, one_pow] at he
    exact hq.ne_one he.symm
  · exact (Nat.sqrt_lt_self hq.one_lt).ne hq'

def Split (q : ℕ) : Prop := q.Prime ∧ (q % 8 = 1 ∨ q % 8 = 7)

theorem split_representation (hq : Split q) :
    ∃ a b : ℤ, a.natAbs ≤ q.sqrt ∧ b.natAbs ≤ q.sqrt ∧ (a ^ 2 - 2 * b ^ 2).natAbs = q := by
  letI : Fact q.Prime := ⟨hq.1⟩
  have h₂ : q ≠ 2 := by have := hq.2; omega
  obtain ⟨r,hr⟩ := (isSquare_iff_exists_sq _).mp ((ZMod.exists_sq_eq_two_iff h₂).mpr hq.2)
  obtain ⟨a,b,ha,hb,hn,he⟩ := short_lattice_point r
  refine ⟨a,b,ha,hb,?_⟩
  have hz : (↑(a ^ 2 - 2 * b ^ 2 : ℤ) : ZMod q) = 0 := by
    push_cast
    rw [he, mul_pow, ← hr, sub_self]
  have hd : q ∣ (a ^ 2 - 2 * b ^ 2).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
  have hpos : 0 < (a ^ 2 - 2 * b ^ 2).natAbs := Int.natAbs_pos.mpr (norm_nonzero hn)
  have hlt := (norm_bound ha hb).trans_lt (Nat.mul_lt_mul_of_pos_left
    (sqrt_sq_lt_prime hq.1) (by decide : 0 < 2))
  obtain ⟨n,he'⟩ := hd
  have hh : n < 2 := by
    rw [he', mul_comm 2] at hlt
    exact (Nat.mul_lt_mul_left hq.1.pos).mp hlt
  have hn' : n ≠ 0 := by rintro rfl; rw [he', mul_zero] at hpos; omega
  rw [he',show n = 1 by omega, mul_one]

end PhaseScales
