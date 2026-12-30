module
public import PriceImaginary.Cayley
public import PriceImaginary.Affine
import Mathlib.Tactic.Ring

/-!
# The affine permutations and recovery in the original coordinates
-/

@[expose] public section

namespace PhasePrices.Imaginary.Affine.Data

open Roots Polynomial

variable {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E]
  {D : K} {s k : ℕ} (d : Data K E D s k)

/-- Raising the norm-one coordinate to the s-th power. -/
def reduce (s : ℕ) (w : GroupOf E (2*(s*k))) : GroupOf E (2*k) := by
  refine ⟨Units.mk0 (val w ^ s) (pow_ne_zero _ (val_ne w)), (mem_rootsOfUnity' ..).mpr ?_⟩
  change (val w ^ s) ^ (2*k) = 1
  rw [← pow_mul, show s*(2*k) = 2*(s*k) by ring, val_pow]

theorem reduce_val (w : GroupOf E (2*(s*k))) :
    val (reduce s w) = val w ^ s := rfl

include d in
theorem k_pos : 0 < k := by have := d.rows; omega

variable [Fintype E] [DecidableEq E]

/-- A permutation for each projective column, including infinity. -/
noncomputable def projective (w : GroupOf E (2*(s*k))) : Equiv.Perm (GroupOf E k) :=
  matching d.hr d.k_pos (reduce s w)

noncomputable def permutation (t : K) : Equiv.Perm (GroupOf E k) :=
  d.projective (d.point t)

theorem projective_val (w : GroupOf E (2*(s*k))) (z : GroupOf E k) :
    val (d.projective w z) = if val w ^ (s*k) = 1 then val z * val w ^ s
      else d.r / (val z * val w ^ s) := by
  change val (exchange d.hr d.k_pos (reduce s w) z) = _
  rw [exchange_val, reduce_val, pow_mul]

include d in
omit [DecidableEq E] in
theorem card_H : Fintype.card (GroupOf E k) = k := by
  let : NeZero k := ⟨d.k_pos.ne'⟩
  exact Nat.card_eq_fintype_card.symm.trans (d.hr.pow (by have := d.rows; omega) rfl).card_rootsOfUnity

include d in
omit [DecidableEq E] in
theorem card_U : Fintype.card (GroupOf E (2*(s*k))) = 2*(s*k) := by
  let : NeZero (2*(s*k)) := ⟨d.sk_pos.ne'⟩
  exact Nat.card_eq_fintype_card.symm.trans d.primitive.card_rootsOfUnity

/-- The same row labels must match at infinity whenever the affine
permutations are satisfied. There is no additional column assumption. -/
theorem recovered (P Q : GroupOf E k → K[X])
    (hp : ∀ z, (P z).natDegree ≤ 2*s) (hq : ∀ z, (Q z).natDegree ≤ 2*s)
    (h : ∀ t z, (P z).eval t = (Q (d.permutation t z)).eval t)
    (z : GroupOf E k) : (P z).coeff (2*s) = (Q z).coeff (2*s) := by
  let g : GroupOf E (2*(s*k)) :=
    ⟨Units.mk0 d.ζ (d.primitive.ne_zero d.sk_pos.ne'), (mem_rootsOfUnity' ..).mpr d.primitive.pow_eq_one⟩
  let w := (Units.coeHom E).comp (rootsOfUnity (2*(s*k)) E).subtype
  have hg : orderOf (w g) = 2*(s*k) := d.primitive.eq_orderOf.symm
  have rot (u : GroupOf E (2*(s*k))) (_ : u ≠ 1) (hu : val u ^ (s*k) = 1) (i : GroupOf E k) :
      val (d.projective u i) = val i * val u ^ s := by rw [projective_val, ite_eq_left hu]
  have ref (u : GroupOf E (2*(s*k))) (_ : u ≠ 1) (hu : val u ^ (s*k) = -1) (i : GroupOf E k) :
      val i * val u ^ s * val (d.projective u i) = d.r := by
    have h₀ : val u ^ (s*k) ≠ 1 := by
      intro he
      apply d.two_ne
      rw [← one_add_one_eq_two, ← neg_eq_iff_add_eq_zero]
      exact hu.symm.trans he
    rw [projective_val, ite_eq_right h₀, mul_div_cancel₀ _ (mul_ne_zero (val_ne i)
      (pow_ne_zero _ (val_ne u)))]
  have he (u : GroupOf E (2*(s*k))) (hu : u ≠ 1) (i : GroupOf E k) :
      (d.chart (P i)).eval (val u) = (d.chart (Q (d.projective u i))).eval (val u) := by
    obtain ⟨t,rfl⟩ := d.covers u hu
    rw [chart_eval _ _ (hp i), chart_eval _ _ (hq _), h]
    rfl
  have hc := affine_missing w g hg d.card_U d.gap d.two_ne d.k_ne val val_injective val_ne
    val_pow d.r d.r_ne (fun z => d.chart (P z)) (fun z => d.chart (Q z))
    (fun _ => d.chart_degree _) (fun _ => d.chart_degree _) d.projective rot ref he z
  rw [chart_infinity, chart_infinity] at hc
  exact (algebraMap K E).injective
    (mul_right_cancel₀ (pow_ne_zero _ (mul_ne_zero d.two_ne d.θ_ne)) hc)

end PhasePrices.Imaginary.Affine.Data
