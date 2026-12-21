import EntropyIncrements.Countable.Data
import EntropyIncrements.EqualityCase
import EntropyIncrements.Unshifted

/-!
# The shifted entropy power inequality and all equality cases

The label of coordinate i has masses w i. The observations X i may
identify labels. Taking the labels to be the actual supports and the maps
to be the inclusions gives the usual statement for independent discrete
summands of finite Shannon entropy. Only the images of these maps need to
lie in the common torsion-free abelian group.
-/

noncomputable section
open Finset Real

namespace EntropyIncrements.Gauss

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J]
    {Ω : I → Type*} {G : Type*} [AddCommGroup G] [IsAddTorsionFree G]
    {w : ∀ i, Ω i → ℝ} (X : ∀ i, Ω i → G)

section Countable

variable (hw : ∀ i x, 0 < w i x) (hs : ∀ i, HasSum (w i) 1)
    (he : ∀ i, Summable (fun x => w i x * (-log (w i x))))
    (block : J → Finset I) (lam : J → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (hpack : ∀ i, (∑ j, if i ∈ block j then lam j else 0) ≤ 1)

include hw hs he hlam hpack

/-- Fractional superadditivity, including the case of zero total entropy. -/
theorem fractional_power :
    (∑ j, lam j * (exp (subsetEntropy w X (block j)) - 1)^2) ≤
      (exp (subsetEntropy w X univ) - 1)^2 := by
  obtain ⟨D, _⟩ := countable_product_data hw hs he X block lam hlam hpack
  exact D.exact_power

/-- When the total entropy is positive there is equality exactly when the
active blocks have weight one in total and none omits a random input. -/
theorem fractional_power_eq_iff (hh : 0 < subsetEntropy w X univ) :
    ((∑ j, lam j * (exp (subsetEntropy w X (block j)) - 1)^2) =
      (exp (subsetEntropy w X univ) - 1)^2) ↔
      RealData.activeWeight lam (fun j => subsetEntropy w X (block j)) = 1 ∧
      ∀ j, 0 < lam j → 0 < subsetEntropy w X (block j) →
        ∀ i ∉ block j, ∀ a b, X i a = X i b := by
  obtain ⟨D, _, hd⟩ := countable_product_data hw hs he X block lam hlam hpack
  exact packing_equality hw hs he block D (fun j => (hd j).differentiable_one) hh
    (fun B hb => fractional_power X hw hs he B (fun _ => 1) (fun _ => zero_le_one) hb)

/-- The uniform estimate for ordinary entropy powers. -/
theorem fractional_unshifted :
    (∑ j, lam j * exp (2*subsetEntropy w X (block j) - 2*subsetEntropy w X univ)) ≤
      1 + ((∑ j, lam j)-1)*exp (-subsetEntropy w X univ) := by
  obtain ⟨D, _⟩ := countable_product_data hw hs he X block lam hlam hpack
  exact D.unshifted

end Countable

/-- A direct finite-sum formulation, without truncation or infinite sums. -/
theorem finite_fractional_power [∀ i, Fintype (Ω i)]
    (hw : ∀ i x, 0 < w i x) (hs : ∀ i, ∑ x, w i x = 1)
    (block : J → Finset I) (lam : J → ℝ) (hlam : ∀ j, 0 ≤ lam j)
    (hpack : ∀ i, (∑ j, if i ∈ block j then lam j else 0) ≤ 1) :
    (∑ j, lam j * (exp (discreteEntropy (weight w)
      (fun a => ∑ i ∈ block j, X i (a i))) - 1)^2) ≤
      (exp (discreteEntropy (weight w) (fun a => ∑ i, X i (a i))) - 1)^2 := by
  obtain ⟨Z, _, hZ⟩ := exists_real_signal_entropy X
  simp_rw [hZ w]
  exact (productData hw hs Z block lam hlam hpack).exact_power

end EntropyIncrements.Gauss
