import EntropySubgroups.Section.Basic

/-!
# Independent sums and the finite label model

These identities also hold when some atoms carry zero mass. A product label
is a pair of inputs, so the entropy on the right groups all collisions of
their sum, including collisions created by torsion.
-/

noncomputable section

open Finset Real EntropyIncrements.Gauss

namespace EntropySubgroups.Section

theorem H_eq_discreteEntropy {α : Type*} [Fintype α] (w : α → ℝ) :
    H w = discreteEntropy w id := by
  classical
  have hat (x : α) : discreteAtom w id x = w x := by
    unfold discreteAtom
    rw [sum_eq_single x]
    · exact if_pos rfl
    · exact fun _ _ h => if_neg h
    · simp
  simp only [H, discreteEntropy, hat]

variable {G : Type*} [AddCommGroup G] [Fintype G] {w v : G → ℝ}

/-- Expectation under the convolution is expectation on independent pairs. -/
theorem conv_test (w v F : G → ℝ) :
    ∑ z, conv w v z * F z = ∑ x, ∑ y, w x * v y * F (x + y) := by
  simp only [conv, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  refine Fintype.sum_equiv (Equiv.subRight x) _ _ fun z => ?_
  change w x * v (z - x) * F z = w x * v (z - x) * F (x + (z - x))
  rw [add_sub_cancel]

theorem IsLaw.conv (hw : IsLaw w) (hv : IsLaw v) : IsLaw (conv w v) := by
  constructor
  · intro z
    exact sum_nonneg fun x _ => mul_nonneg (hw.1 x) (hv.1 _)
  · simpa only [mul_one, ← mul_sum, hv.2, hw.2] using conv_test w v (fun _ => 1)

/-- The mass at a pair's value is a sum over the full fibre of addition. -/
theorem discreteAtom_add (w v : G → ℝ) (z : G × G) :
    discreteAtom (fun a : G × G => w a.1 * v a.2) (fun a => a.1 + a.2) z =
      conv w v (z.1 + z.2) := by
  classical
  unfold discreteAtom conv
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (z.1 + z.2 - x)]
  · exact if_pos (add_sub_cancel x (z.1 + z.2))
  · intro y _ h
    exact if_neg (fun he => h (eq_sub_iff_add_eq'.mpr he))
  · simp

theorem Hsum_eq_discreteEntropy (w v : G → ℝ) :
    Hsum w v = discreteEntropy (fun a : G × G => w a.1 * v a.2) (fun a => a.1 + a.2) := by
  unfold Hsum H discreteEntropy
  rw [conv_test w v (fun z => -log (conv w v z)), Fintype.sum_prod_type]
  simp only [discreteAtom_add]

end EntropySubgroups.Section
