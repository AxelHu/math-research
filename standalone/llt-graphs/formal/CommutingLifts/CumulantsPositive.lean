module
public import CommutingLifts.CumulantsBoundary
public import CommutingLifts.CumulantsSize

/-!
# Schur positivity of LLT and modified Macdonald cumulants, in the polynomial ring
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Grid.Setting
open ColorTable Restrictions Finset Stock Alternant Polynomial
open scoped Classical
attribute [local instance] ChainWeight.partType
variable {T V C : Type*} [LinearOrder T] [LinearOrder V] [LinearOrder C]
    [Fintype V] [Fintype C] [Fintype T] {g : Grid V C T} {s n : ℕ}
    (D : g.Setting s)

/-- Shifted LLT cumulants in the ordinary Schur basis over ℤ[q]. -/
theorem schur_positive (n : ℕ) :
    ∃ p : (Fin n → ℕ) → ℕ[X],
      (∀ a, Antitone a → schurCoeff a (D.cumulant n) = (p a).map (Nat.castRingHom ℤ)) ∧
      D.cumulant n = ∑ a ∈ partitions n (Fintype.card V),
        MvPolynomial.C ((p a).map (Nat.castRingHom ℤ)) * schurPoly ℤ[X] a :=
  positive_expansion (fun q : ℕ[X] => q.map (Nat.castRingHom ℤ)) D.weighted
    (Alternant.nonzero s) ((D.raw_eq n).symm.trans (D.normalization n))
    (cancel_symmetric (Alternant.nonzero s) (D.normalization n) (D.symmetric n))
    D.positive_cumulant

end Grid.Setting

namespace Input.Rows
open Alternant Finset Polynomial Ribbon
open scoped Classical
variable {s n H : ℕ} (A : Rows s H)

def size := ∑ c, ∑ i, A.len c i

theorem card_boxes : Fintype.card (Box A.height) = A.size := by
  have he (i : Fin H) :
      (∑ t, if i.val < A.height t then 1 else 0) = ∑ c, A.len c i := by
    simpa only [partialRow,ite_true] using A.componentwise (fun _ => True) i
  unfold Box size
  rw [Fintype.card_sigma,sum_comm (f := A.len)]
  simp_rw [Fintype.card_fin,← he]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun t _ => (count_slots _ _ (A.height_le t)).symm

/-- Modified Macdonald cumulants on componentwise sums in the
ordinary basis, with a single simultaneous family of coefficients. -/
theorem schur_positive (n : ℕ) :
    ∃ p : (Fin n → ℕ) → Polynomial ℕ[X],
      (∀ a, Antitone a → schurCoeff a (A.cumulant n) = liftQT (p a)) ∧
      A.cumulant n = ∑ a ∈ partitions n A.size, MvPolynomial.C (liftQT (p a)) * schurPoly QT a := by
  rw [← A.card_boxes]
  have hs := (A.macdonald_cumulant n).choose_spec.2
  refine positive_expansion liftQT (full (h := A.height) A.color)
    (C_ne_zero.mpr (Alternant.nonzero s)) ?_ hs.1 hs.2.1
  rw [← A.normalization,A.raw_eq,numerator_eq]
  rfl

theorem no_letters (h : A.size ≠ 0) : A.cumulant 0 = 0 := by
  obtain ⟨_,_,he⟩ := A.schur_positive 0
  rw [he]
  refine sum_eq_zero fun a ha => ?_
  exact (h (by rw [← (member.mp ha).2]; simp)).elim

end Input.Rows

end Cumulants

end
end CommutingLifts
