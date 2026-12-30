module

public import CommutingLifts.NestedIdealsRegular

/-!
# Exact coordinate order of a pivot

In (2.2), eᵢ = max(a − λᵢ, 0). The pair exponents b can be arbitrary
here. A single extra power of yᵢ dividing the product D H(yᵢ)
forces the specialization of H(yᵢ) at yᵢ = 0 to vanish. This uses
the exact factorization of D, without unique factorization in the
coefficient ring.
-/

@[expose] public section

namespace CommutingLifts.NestedIdeals
noncomputable section

open MvPolynomial Finset
open scoped Classical

variable {ι R : Type*} [CommRing R]

variable [Fintype ι] (e : ι → ℕ) (edges : Finset (ι × ι)) (b : ι × ι → ℕ)

def pivot (R : Type*) [CommRing R] : YRing ι R :=
  (∏ i, X i ^ e i) * ∏ p ∈ edges, (X p.1 - X p.2) ^ b p

theorem regular_pivot (h : ∀ p ∈ edges, p.1 ≠ p.2) :
    IsLeftRegular (pivot e edges b R) := by
  apply IsLeftRegular.mul
  · exact IsLeftRegular.prod fun _ _ => (isRegular_X_pow _).left
  · exact IsLeftRegular.prod fun p hp => (regular_diff (h p hp)).pow _

private def rest (R : Type*) [CommRing R] (i : ι) : YRing ι R :=
  (∏ j ∈ univ.erase i, X j ^ e j) * ∏ p ∈ edges, (X p.1 - X p.2) ^ b p

private theorem split_at (i : ι) :
    pivot e edges b R = X i ^ e i * rest e edges b R i := by
  unfold pivot rest
  rw [← mul_assoc, Finset.mul_prod_erase _ (fun j => (X j : YRing ι R) ^ e j) (mem_univ i)]

private theorem regular_rest (h : ∀ p ∈ edges, p.1 ≠ p.2) (i : ι) :
    IsLeftRegular (eraseAt i (rest e edges b R i)) := by
  rw [rest,map_mul,map_prod,map_prod]
  apply IsLeftRegular.mul
  · refine IsLeftRegular.prod fun j hj => ?_
    rw [map_pow,erase_other (mem_erase.mp hj).1]
    exact (isRegular_X_pow _).left
  · refine IsLeftRegular.prod fun p hp => ?_
    rw [map_pow]
    exact (regular_erased_diff i (h p hp)).pow _

theorem extra_power (h : ∀ p ∈ edges, p.1 ≠ p.2)
    (i : ι) (c : YRing ι R) (hd : X i ^ (e i + 1) ∣ pivot e edges b R * c) :
    eraseAt i c = 0 := by
  obtain ⟨p,hp⟩ := hd
  rw [split_at,pow_succ,mul_assoc,mul_assoc] at hp
  have he := (isRegular_X_pow _).left hp
  have hev := congrArg (eraseAt i) he
  rw [map_mul,map_mul,erase_variable,zero_mul] at hev
  exact cancel_zero (regular_rest e edges b h i) hev

end
end CommutingLifts.NestedIdeals
