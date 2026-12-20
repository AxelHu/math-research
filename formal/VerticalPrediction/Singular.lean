import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Balanced factors for a finite complex matrix

Diagonalize the Gram matrix. Only the nonzero eigenvalues are used.
The two weighted sums of squares recover the row and column energies
exactly. The result also covers the zero matrix and empty index sets.
-/

namespace VerticalPrediction

open Matrix ComplexConjugate
noncomputable section

variable {R S : Type*} [Fintype R] [Fintype S]

def energy {ι : Type*} [Fintype ι] (x : ι → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

lemma energy_nonneg {ι : Type*} [Fintype ι] (x : ι → ℂ) : 0 ≤ energy x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype R] in
lemma row_gram (V : Matrix R S ℂ) (r : R) :
    (V * Vᴴ) r r = (energy (V r) : ℂ) := by
  simp only [energy, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_sum]

omit [Fintype S] in
lemma col_gram (V : Matrix R S ℂ) (s : S) :
    (Vᴴ * V) s s = (energy (fun r => V r s) : ℂ) := by
  simp only [energy, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    Complex.ofReal_sum]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

structure Factors (V : Matrix R S ℂ) where
  active : Finset S
  left : R → S → ℂ
  right : S → S → ℂ
  weight : S → ℝ
  size : active.card = V.rank
  nonneg : ∀ i, 0 ≤ weight i
  left_unit : ∀ i ∈ active, energy (fun r => left r i) = 1
  right_unit : ∀ i ∈ active, energy (fun s => right s i) = 1
  expansion : ∀ r s, V r s =
    ∑ i ∈ active, (weight i : ℂ) * left r i * conj (right s i)
  rows : ∀ r, (∑ i ∈ active, (weight i * ‖left r i‖)^2) = energy (V r)
  cols : ∀ s, (∑ i ∈ active, (weight i * ‖right s i‖)^2) =
    energy (fun r => V r s)

open scoped ComplexOrder

def factors (V : Matrix R S ℂ) : Factors V := by
  classical
  let h := Matrix.posSemidef_conjTranspose_mul_self V
  let eig := h.isHermitian.eigenvalues
  let W : Matrix S S ℂ := h.isHermitian.eigenvectorUnitary
  let X := V * W
  let I := Finset.univ.filter (fun i => eig i ≠ 0)
  let w (i : S) := Real.sqrt (eig i)
  let Y (r : R) (i : S) := X r i / (w i : ℂ)
  have heig (i : S) : 0 ≤ eig i := h.eigenvalues_nonneg i
  have hw (i : S) : 0 ≤ w i := Real.sqrt_nonneg _
  have hw2 (i : S) : w i ^ 2 = eig i := Real.sq_sqrt (heig i)
  have hWW : W * Wᴴ = 1 := Unitary.coe_mul_star_self h.isHermitian.eigenvectorUnitary
  have hWW' : Wᴴ * W = 1 := Unitary.coe_star_mul_self h.isHermitian.eigenvectorUnitary
  have hXX : Xᴴ * X = diagonal (fun i => (eig i : ℂ)) := by
    have hr := h.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rw [Unitary.conjStarAlgAut_star_apply, RCLike.ofReal_eq_complex_ofReal] at hr
    dsimp [X]
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Wᴴ Vᴴ]
    exact hr
  have hV : Vᴴ * V = W * diagonal (fun i => (eig i : ℂ)) * Wᴴ := by
    have hr := h.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, RCLike.ofReal_eq_complex_ofReal] at hr
    exact hr
  have hx (i : S) : energy (fun r => X r i) = eig i := by
    apply Complex.ofReal_injective
    rw [← col_gram, hXX, Matrix.diagonal_apply_eq]
  have hzero (i : S) (hi : i ∉ I) (r : R) : X r i = 0 := by
    have he : eig i = 0 := by simpa [I] using hi
    have hsum := (hx i).trans he
    have hsq := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => sq_nonneg ‖X j i‖)).mp hsum r (Finset.mem_univ _)
    simpa using hsq
  have hn (i : S) (hi : i ∈ I) : w i ≠ 0 := by
    have he : eig i ≠ 0 := (Finset.mem_filter.mp hi).2
    intro hh
    exact he (by rw [← hw2, hh]; simp)
  have hrec (r : R) (i : S) (hi : i ∈ I) : (w i : ℂ) * Y r i = X r i :=
    mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hn i hi))
  refine ⟨I,Y,W,w,?_,hw,?_,?_,?_,?_,?_⟩
  · rw [← Matrix.rank_conjTranspose_mul_self V,
      h.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  · intro i hi
    have he := hn i hi
    simp only [energy, Y, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i),
      div_pow, ← Finset.sum_div]
    change energy (fun r => X r i) / w i ^ 2 = 1
    rw [hx, ← hw2, div_self (pow_ne_zero _ he)]
  · intro i _
    apply Complex.ofReal_injective
    rw [← col_gram, hWW', Matrix.one_apply_eq, Complex.ofReal_one]
  · intro r s
    have hh : X * Wᴴ = V := by
      rw [show X = V * W from rfl, Matrix.mul_assoc, hWW, Matrix.mul_one]
    calc
      _ = ∑ i, X r i * conj (W s i) := by
        rw [← hh]
        simp [Matrix.mul_apply]
      _ = ∑ i ∈ I, X r i * conj (W s i) := by
        refine (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)).symm
        rw [hzero i hi, zero_mul]
      _ = _ := Finset.sum_congr rfl fun i hi => by rw [hrec r i hi]
  · intro r
    have hh : X * Xᴴ = V * Vᴴ := by
      dsimp [X]
      rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc V W,
        hWW, Matrix.mul_one]
    calc
      _ = ∑ i ∈ I, ‖X r i‖ ^ 2 := by
        refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [← hrec r i hi, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hw i)]
      _ = energy (X r) := by
        refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
        simp [hzero i hi]
      _ = _ := by
        apply Complex.ofReal_injective
        rw [← row_gram, ← row_gram, hh]
  · intro s
    calc
      _ = ∑ i, (w i * ‖W s i‖)^2 := by
        refine Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => ?_)
        have he : eig i = 0 := by simpa [I] using hi
        rw [mul_pow, hw2, he, zero_mul]
      _ = _ := by
        apply Complex.ofReal_injective
        rw [← col_gram, hV, Matrix.mul_apply, Complex.ofReal_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Complex.star_def,
          mul_pow, hw2, Complex.ofReal_mul, mul_comm (W s i), mul_assoc,
          Complex.mul_conj, Complex.normSq_eq_norm_sq]

end
end VerticalPrediction
