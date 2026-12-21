import EntropyIncrements.Product.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FreeModule.PID

/-!
# Simultaneous realization of finite signals on the real line

All signal values generate one finitely generated subgroup of the torsion-free
ambient group. Send an integral basis of that subgroup to a rationally
independent family of reals. This preserves the fibres of every partial sum
with one choice of real signals, independent of the weights.
-/

noncomputable section

open Finset

namespace EntropyIncrements.Gauss

variable {G : Type*}

section Fibres

variable {ι : Type*} [Fintype ι]

open Classical in
/-- Total mass at the signal value of the label `i`. -/
def discreteAtom (w : ι → ℝ) (Y : ι → G) (i : ι) : ℝ :=
  ∑ j, if Y j = Y i then w j else 0

/-- The finite discrete entropy, combining all labels of the same value. -/
def discreteEntropy (w : ι → ℝ) (Y : ι → G) : ℝ :=
  ∑ i, w i * (-Real.log (discreteAtom w Y i))

theorem discreteAtom_eq_atom (w : ι → ℝ) {Y : ι → G} {Z : ι → ℝ}
    (h : ∀ a b, Y a = Y b ↔ Z a = Z b) (i : ι) :
    discreteAtom w Y i = atom w Z i := by
  classical
  unfold discreteAtom atom
  refine sum_congr rfl fun j _ => ?_
  simp only [h j i]

theorem discreteEntropy_eq_entropy (w : ι → ℝ) {Y : ι → G} {Z : ι → ℝ}
    (h : ∀ a b, Y a = Y b ↔ Z a = Z b) :
    discreteEntropy w Y = entropy w Z := by
  simp only [discreteEntropy, entropy, discreteAtom_eq_atom w h]

end Fibres

variable [AddCommGroup G] [IsAddTorsionFree G]

private theorem real_embedding_of_finite_span (S : Submodule ℤ G) [Module.Finite ℤ S] :
    ∃ φ : S →ₗ[ℤ] ℝ, Function.Injective φ := by
  obtain ⟨n, b⟩ := Module.basisOfFiniteTypeTorsionFree' (R := ℤ) (M := S)
  have hn : (n : Cardinal) ≤ Module.rank ℚ ℝ := by
    rw [Real.rank_rat_real]
    exact (Cardinal.natCast_lt_aleph0.trans Cardinal.aleph0_lt_continuum).le
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank hn
  refine ⟨b.constr ℤ v, LinearMap.injective_of_linearIndependent b.span_eq ?_⟩
  have hc : ⇑(b.constr ℤ v) ∘ b = v := funext (b.constr_basis ℤ v)
  rw [hc]
  exact hv.restrict_scalars' ℤ

variable {I : Type*} [Fintype I] {Ω : I → Type*} [∀ i, Fintype (Ω i)]

/-- Every block has the same collision relation before and after one
simultaneous real realization. No order or metric on `G` is required. -/
theorem exists_real_signal (X : ∀ i, Ω i → G) :
    ∃ Z : ∀ i, Ω i → ℝ, ∀ (s : Finset I) (a b : ∀ i, Ω i),
      (∑ i ∈ s, X i (a i)) = (∑ i ∈ s, X i (b i)) ↔
      (∑ i ∈ s, Z i (a i)) = (∑ i ∈ s, Z i (b i)) := by
  let values := fun p : Σ i, Ω i => X p.1 p.2
  let S := Submodule.span ℤ (Set.range values)
  haveI : Module.Finite ℤ S := Module.Finite.span_of_finite ℤ (Set.finite_range values)
  let Y : ∀ i, Ω i → S := fun i x =>
    ⟨X i x, Submodule.subset_span (show X i x ∈ Set.range values from ⟨⟨i, x⟩, rfl⟩)⟩
  obtain ⟨φ, hφ⟩ := real_embedding_of_finite_span S
  refine ⟨fun i x => φ (Y i x), ?_⟩
  intro s a b
  have hsum (c : ∀ i, Ω i) : (∑ i ∈ s, X i (c i)) = S.subtype (∑ i ∈ s, Y i (c i)) := by
    rw [map_sum]
    rfl
  rw [hsum a, hsum b, S.subtype_injective.eq_iff, ← map_sum, ← map_sum, hφ.eq_iff]

variable [DecidableEq I]

/-- The same real signals work simultaneously for all product laws and
all blocks. The finite identities even hold without normalizing the weights. -/
theorem exists_real_signal_entropy (X : ∀ i, Ω i → G) :
    ∃ Z : ∀ i, Ω i → ℝ,
      (∀ (s : Finset I) (a b : ∀ i, Ω i),
        (∑ i ∈ s, X i (a i)) = (∑ i ∈ s, X i (b i)) ↔
        (∑ i ∈ s, Z i (a i)) = (∑ i ∈ s, Z i (b i))) ∧
      ∀ (w : ∀ i, Ω i → ℝ) (s : Finset I),
        discreteEntropy (weight w) (fun a => ∑ i ∈ s, X i (a i)) =
          entropy (weight w) (fun a => ∑ i ∈ s, Z i (a i)) := by
  obtain ⟨Z, hZ⟩ := exists_real_signal X
  exact ⟨Z, hZ, fun w s => discreteEntropy_eq_entropy (weight w) (hZ s)⟩

end EntropyIncrements.Gauss
