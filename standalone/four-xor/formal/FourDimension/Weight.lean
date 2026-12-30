module

public import FourDimension.Tensor
public import FourSupport.Weight

@[expose] public section

noncomputable section

namespace FourDimension

open FourGame FourReverse FourClasses


open FourSupport Module.End

variable {X G : Type*} [Fintype X] [DecidableEq X] [AddCommGroup G] [Finite G]
  {D : Diagonal G} {s : G × G → Angle} {B : Pairing G}
  {A : I → G → Operator X} {ψ : Space (I → X)}

lemma weight_le (K : Submodule ℂ (Space X)) (i : I) (hn : ‖ψ‖ = 1) :
    ‖projected K i ψ‖^2 ≤ 1 := by
  have hu := norm_inner_le_norm (𝕜 := ℂ) ψ (atPlayer i (projection K) ψ)
  rw [projection_expectation, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (norm_nonneg _), hn, one_mul] at hu
  change ‖projected K i ψ‖^2 ≤ ‖projected K i ψ‖ at hu
  nlinarith [sq_nonneg (‖projected K i ψ‖ - 1)]

/-- The spectral form of a lower bound on min-entropy, without taking
logarithms. The player and the eigenvalue are arbitrary. -/
theorem eigenvalue_bound (hr : Represents D B s)
    (hA : ∀ j x, (A j x).IsSymmetric ∧ Function.Involutive (A j x))
    (hn : ‖ψ‖ = 1) (hw : Wins D s A ψ) (i : I) {r : ℝ}
    (he : HasEigenvalue (reduced i ψ) (r : ℂ))
    {d : ℕ} (hd : 0 < d) (h : d^2 ≤ least D B) :
    r ≤ 1 / (d : ℝ) := by
  apply (le_div_iff₀ (by exact_mod_cast hd : (0 : ℝ) < d)).mpr
  by_cases hpos : 0 < r
  · let K := eigenspace (reduced i ψ) (r : ℂ)
    have hm : d ≤ Module.finrank ℂ K :=
      (Nat.pow_le_pow_iff_left (by decide : (2:ℕ) ≠ 0)).mp
        (h.trans (multiplicity hr hA hw i hpos he))
    have hu := weight_le K i hn
    have heq : ‖projected K i ψ‖^2 = r * (Module.finrank ℂ K : ℝ) := weight i ψ r
    rw [heq] at hu
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm) hpos.le).trans hu
  exact le_trans (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hpos) (Nat.cast_nonneg _)) zero_le_one

end FourDimension
