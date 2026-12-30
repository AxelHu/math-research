module
public import PriceImaginary.Alphabet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Affine rows and their incidence with the marked line

The positive rows are constructed over the extension and descended
coefficient by coefficient. The negative rows descend as multiples
of the given line generator. Evaluation at θ distinguishes all
positive rows modulo that line.
-/

@[expose] public section

namespace PhasePrices.Imaginary.Affine.Data

open Polynomial Roots

variable {K E : Type*} [Field K] [Fintype K] [Field E] [Algebra K E]
  {D : K} {s k : ℕ} (d : Data K E D s k)

local notation "ι" => algebraMap K E
local notation "φ" => FiniteField.frobeniusAlgHom K E

def a (z : GroupOf E k) : E := d.γ * val z

def b (z : GroupOf E k) : E := d.γ * (d.r / val z)

theorem swap_a (z : GroupOf E k) : φ (d.a z) = d.b z := by
  rw [a, b, map_mul, d.twist, d.invert_z, div_eq_mul_inv]
  ring

theorem swap_b (z : GroupOf E k) : φ (d.b z) = d.a z := by
  rw [a, b, map_mul, map_div₀, d.twist, d.invert_z, d.invert_r]
  have := d.r_ne
  field_simp

noncomputable def first (z : GroupOf E k) : E[X] :=
  C (d.a z) * (X + C d.θ) ^ (2*s) + C (d.b z) * (X - C d.θ) ^ (2*s)

theorem first_descends (z : GroupOf E k) :
    ∃ P : Alphabet K s, P.val.map ι = d.first z := by
  have h : (d.first z).map (φ).toRingHom = d.first z := by
    simp only [first, Polynomial.map_add, Polynomial.map_mul, map_C, Polynomial.map_pow,
      map_X, Polynomial.map_sub, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      d.swap_a, d.swap_b, d.flip, map_neg, sub_neg_eq_add, ← sub_eq_add_neg]
    exact add_comm _ _
  obtain ⟨P,hP⟩ := descend_poly h
  refine ⟨⟨P, mem_alphabet.mpr ?_⟩, hP⟩
  rw [← natDegree_map_eq_of_injective (ι).injective P, hP, first]
  apply (natDegree_add_le ..).trans
  apply max_le
  · apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_pow, natDegree_X_add_C, mul_one]
  · apply (natDegree_C_mul_le _ _).trans
    rw [natDegree_pow, natDegree_X_sub_C, mul_one]

noncomputable def positive (z : GroupOf E k) : Alphabet K s :=
  (d.first_descends z).choose

theorem map_positive (z : GroupOf E k) :
    (d.positive z).val.map ι = d.first z := (d.first_descends z).choose_spec

theorem scalar_descends (z : GroupOf E k) : d.a z + d.b z ∈ Set.range ι := by
  apply descend
  rw [map_add, d.swap_a, d.swap_b, add_comm]

noncomputable def negative (z : GroupOf E k) : Alphabet K s :=
  (d.scalar_descends z).choose • base D s

theorem map_negative (z : GroupOf E k) :
    (d.negative z).val.map ι = C (d.a z + d.b z) * (X ^ 2 - C (ι D)) ^ s := by
  change ((d.scalar_descends z).choose • (X ^ 2 - C D) ^ s).map ι = _
  rw [Polynomial.map_smul, (d.scalar_descends z).choose_spec, Polynomial.map_pow,
    Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, Polynomial.smul_eq_C_mul]

theorem negative_mem (z : GroupOf E k) : d.negative z ∈ line D s :=
  Submodule.mem_span_singleton.mpr ⟨_, rfl⟩

theorem line_zero (P : Alphabet K s) (h : P ∈ line D s) :
    (P.val.map ι).eval d.θ = 0 := by
  obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp h
  change ((c • (X ^ 2 - C D) ^ s).map ι).eval d.θ = 0
  rw [Polynomial.map_smul, eval_smul, Polynomial.map_pow, Polynomial.map_sub,
    Polynomial.map_pow, map_X, map_C, eval_pow, eval_sub, eval_pow, eval_X, eval_C,
    d.square, sub_self, zero_pow d.s_pos.ne', smul_zero]

theorem eval_positive (z : GroupOf E k) :
    ((d.positive z).val.map ι).eval d.θ = d.γ * val z * (2 * d.θ) ^ (2*s) := by
  rw [d.map_positive, first, eval_add, eval_mul, eval_mul, eval_pow, eval_pow,
    eval_add, eval_sub, eval_X, eval_C, eval_C, eval_C, sub_self,
    zero_pow (Nat.mul_pos (by decide : 0 < 2) d.s_pos).ne', mul_zero, add_zero, two_mul d.θ, a]

theorem positive_outside (z : GroupOf E k) : d.positive z ∉ line D s := by
  intro h
  have he := d.line_zero _ h
  rw [eval_positive] at he
  exact mul_ne_zero (mul_ne_zero d.γ_ne (val_ne z))
    (pow_ne_zero _ (mul_ne_zero d.two_ne d.θ_ne)) he

theorem separated (x y : GroupOf E k) (hne : x ≠ y) :
    d.positive x - d.positive y ∉ line D s := by
  intro h
  have he := d.line_zero _ h
  change (((d.positive x).val - (d.positive y).val).map ι).eval d.θ = 0 at he
  rw [Polynomial.map_sub, eval_sub, eval_positive, eval_positive, sub_eq_zero] at he
  exact hne (val_injective (mul_left_cancel₀ d.γ_ne
    (mul_right_cancel₀ (pow_ne_zero _ (mul_ne_zero d.two_ne d.θ_ne)) he)))

end PhasePrices.Imaginary.Affine.Data
