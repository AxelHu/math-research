module

public import CommutingLifts.NestedIdealsInterpolation

/-!
# The marked-point extra column

A legal polynomial of degree at most z omits exactly those degree-z
coefficients whose monomials contain every variable from T. In
particular if T is empty the whole last column is absent. These
are the restrictions in (4.1), with the lower powers unrestricted.
-/

@[expose] public section

namespace CommutingLifts.NestedIdeals
noncomputable section

open MvPolynomial Finset
open scoped Classical

variable {ι R : Type*} [CommRing R]

/-- The coefficient restriction is on monomials, not just on their sum. -/
def Legal (Z T : Finset ι) (H : Column ι R) : Prop :=
  H.natDegree ≤ Z.card ∧
  ∀ d ∈ (H.coeff Z.card).support, ¬ ∀ i ∈ T, 0 < d i

variable [Fintype ι] (e : ι → ℕ) (edges : Finset (ι × ι)) (b : ι × ι → ℕ)

/-- Independence of the marked pivot block. The first group of
readings vanishes, the second group has one extra coordinate power. -/
theorem extra_column {Z T : Finset ι} {H : Column ι R}
    (hneq : ∀ p ∈ edges, p.1 ≠ p.2) (hdis : Disjoint Z T) (hlegal : Legal Z T H)
    (hz : ∀ i ∈ Z, pivot e edges b R * H.eval (X i) = 0)
    (ht : ∀ i ∈ T, X i ^ (e i + 1) ∣ pivot e edges b R * H.eval (X i)) :
    H = 0 := by
  have hroots : ∀ i ∈ Z, H.eval (X i) = 0 :=
    fun i hi => cancel_zero (regular_pivot e edges b hneq) (hz i hi)
  have htop : H.coeff Z.card = 0 := by
    apply MvPolynomial.ext
    intro d
    change (H.coeff Z.card).coeff d = (0 : R)
    by_contra h
    have hd := mem_support_iff.mpr h
    apply hlegal.2 d hd
    intro i hi
    have hiZ : i ∉ Z := fun him => disjoint_left.mp hdis him hi
    have he := extra_power e edges b hneq i _ (ht i hi)
    exact support_positive (extra_root hroots hlegal.1 hiZ he) hd
  rw [interpolate hroots hlegal.1, htop, map_zero, zero_mul]

end
end CommutingLifts.NestedIdeals
