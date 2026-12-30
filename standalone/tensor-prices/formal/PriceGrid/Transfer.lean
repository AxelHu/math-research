module

public import PriceGrid.Branches

/-!
# The coherent transformation of the whole grid

A basis vector is specified by all the origin words and the extra pair
letters. The retained pair halves are output indices. Each check factor
acts only on its local row. Their product, restricted to the frame basis,
has orthonormal columns even before using the triangular ordering.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Grid
open scoped Classical Matrix

variable {J O Z : Type} {A : J → Type} [∀ j, AddCommGroup (A j)]
variable (g : Layout J O Z) (C : AddSubgroup ((j : J) → A j)) (u : J → ℝ)
variable [Fintype J] (P : ∀ j, Port (A j)) [Fintype Z] [∀ j, Fintype (A j)]

def localProduct (σ : Z → Outcome C u) (x : Frame g C) : ℂ :=
  ∏ z, instrument C u P (σ z) (readRow g C x z)

theorem localProduct_isometry (hu : Function.Injective u) (x y : Frame g C) :
    ∑ σ, star (localProduct g C u P σ x) * localProduct g C u P σ y =
      if x = y then 1 else 0 := by
  simp only [localProduct,star_prod,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun z a => star (instrument C u P a (readRow g C x z)) *
    instrument C u P a (readRow g C y z))]
  simp only [instrument_isometry C u P hu, Fintype.prod_ite_zero,
    ← funext_iff,(readRow_injective g C).eq_iff,Finset.prod_const_one]

def transfer : Matrix ((Z → Outcome C u) × Boundary g A) (Frame g C) ℂ :=
  Matrix.of fun e x => if x.2 = e.2 then localProduct g C u P e.1 x else 0

/-- The identity on the right is on the full space of frames. -/
theorem transfer_isometry (hu : Function.Injective u) :
    (transfer g C u P)ᴴ * transfer g C u P = 1 := by
  ext x y
  rw [Matrix.mul_apply,Matrix.one_apply,Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply,transfer,Matrix.of_apply]
  by_cases hv : x.2 = y.2
  · simp only [hv,apply_ite star,star_zero,ite_mul,zero_mul,Fintype.sum_ite_eq,ite_true]
    exact localProduct_isometry g C u P hu x y
  · have hx : x ≠ y := fun e => hv (congrArg Prod.snd e)
    simp only [apply_ite star,star_zero,ite_mul,zero_mul,Fintype.sum_ite_eq,
      ite_eq_right hx,ite_eq_right (Ne.symm hv),mul_zero, Finset.sum_const_zero]

variable [Fintype O]

def inputVector (f : Frame g C → ℂ) (x : Frame g C) : ℂ :=
  f x / (Real.sqrt (Fintype.card (Frame g C)) : ℂ)

theorem input_unit (f : Frame g C → ℂ) (hf : ∀ x, ‖f x‖ = 1) :
    ∑ x, ‖inputVector g C f x‖ ^ 2 = 1 := by
  simp only [inputVector, norm_div, hf, Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), div_pow,one_pow,Real.sq_sqrt (Nat.cast_nonneg _),
    Finset.sum_const, Finset.card_univ,nsmul_eq_mul]
  rw [← mul_div_assoc, mul_one, div_self (Nat.cast_ne_zero.mpr Fintype.card_pos.ne')]

theorem measured_entry (σ : Z → Outcome C u) (y : Boundary g A) (f : Frame g C → ℂ) :
    (transfer g C u P *ᵥ inputVector g C f) (σ,y) = amplitude g C u P σ f y := by
  rw [Matrix.mulVec_apply, dotProduct,Fintype.sum_prod_type]
  simp only [Matrix.row,transfer, Matrix.of_apply,ite_mul,zero_mul, Fintype.sum_ite_eq',
    localProduct,inputVector,amplitude]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

end PhasePrices.Grid
