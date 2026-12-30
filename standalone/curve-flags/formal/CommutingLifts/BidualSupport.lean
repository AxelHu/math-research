module
public import Mathlib.Data.Nat.Basic

/-!
# Vanishing of the last row of the bidual spectral sequence
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Shift

/- We use the representative form of the two page axioms.
A page class to be advanced must be closed; its image is zero
exactly for boundaries. Nothing here constructs the spectral
sequence or proves the geometric input to its second page. -/

namespace Bidual

universe u

/-- Column i is the negative of the vertical cohomological index.
The outgoing differential from (q,-i) ends at (q+r,-i-r+1).
Only zero, the differential, and the cycles-to-next-page map matter. -/
structure Pages where
  term : ℕ → ℤ → ℤ → Type u
  zero : ∀ r i q, term r i q
  d : ∀ r i q, term r i q → term r (i + r - 1) (q + r)
  d_zero : ∀ r i q, d r i q (zero r i q) = zero r (i + r - 1) (q + r)
  advance : ∀ r i q, {z : term r i q // d r i q z = zero r (i + r - 1) (q + r)} →
    term (r+1) i q
  onto : ∀ r i q, 2 ≤ r → Function.Surjective (advance r i q)
  exact : ∀ r i q, 2 ≤ r → ∀ z, advance r i q z = zero (r+1) i q ↔
    ∃ y : term r (i - r + 1) (q - r), HEq (d r (i - r + 1) (q - r) y) z.val

variable (P : Pages)

/-- Vanishing of an entry without requiring an algebraic model for its group. -/
def Vanishes (r : ℕ) (i q : ℤ) : Prop := ∀ x : P.term r i q, x = P.zero r i q

lemma zero_transport {r : ℕ} {i i' q q' : ℤ} (h : i = i') (g : q = q') :
    HEq (P.zero r i q) (P.zero r i' q') := by
  subst i' q'
  rfl

lemma boundary_zero {r : ℕ} {i q : ℤ} (hr : 2 ≤ r)
    (z : {x : P.term r i q // P.d r i q x = P.zero r (i + r - 1) (q + r)})
    (hz : z.val = P.zero r i q) :
    P.advance r i q z = P.zero (r+1) i q := by
  apply (P.exact r i q hr z).mpr
  refine ⟨P.zero _ _ _, ?_⟩
  rw [P.d_zero, hz]
  exact zero_transport P (by omega) (by omega)

lemma vanish_next {r : ℕ} {i q : ℤ} (hr : 2 ≤ r) (h : Vanishes P r i q) :
    Vanishes P (r+1) i q := by
  intro x
  obtain ⟨z, rfl⟩ := P.onto r i q hr x
  exact boundary_zero P hr z (h _)

lemma persists {r : ℕ} {i q : ℤ} (hr : 2 ≤ r) (h : Vanishes P 2 i q) :
    Vanishes P r i q := by
  induction r, hr using Nat.le_induction with
  | base => exact h
  | succ r hr ih => exact vanish_next P hr ih

lemma isolated {r : ℕ} {i q : ℤ} (hr : 2 ≤ r)
    (incoming : Vanishes P r (i - r + 1) (q - r))
    (outgoing : Vanishes P r (i + r - 1) (q + r))
    (next : Vanishes P (r+1) i q) : Vanishes P r i q := by
  intro x
  let z := (⟨x, outgoing _⟩ :
    {x : P.term r i q // P.d r i q x = P.zero r (i + r - 1) (q + r)})
  obtain ⟨y, hy⟩ := (P.exact r i q hr z).mp (next _)
  rw [incoming y, P.d_zero] at hy
  exact eq_of_heq (HEq.trans hy.symm (zero_transport P (by omega) (by omega)))

/-- For a polynomial ring of dimension 2R+1 the exceptional last row
cannot receive a differential. The column bound and the two possible
heights on page two, together with convergence off total degree zero,
already rule out that row. -/
theorem no_last_row (R : ℕ)
    (support : ∀ i q : ℤ,
      ¬ (0 ≤ i ∧ i ≤ R ∧ (q = 2*i ∨ q = 2*R+1)) → Vanishes P 2 i q)
    (converges : ∀ i q : ℤ, q ≠ i → ∃ r ≥ 2, Vanishes P r i q)
    (i : ℤ) : Vanishes P 2 i (2*R+1) := by
  by_cases h : 0 ≤ i ∧ i ≤ R
  · obtain ⟨r, hr, hv⟩ := converges i (2*R+1) (by omega)
    induction r, hr using Nat.le_induction with
    | base => exact hv
    | succ r hr ih =>
      apply ih
      exact isolated P hr (persists P hr (support _ _ (by omega)))
        (persists P hr (support _ _ (by omega))) hv
  · exact support _ _ (by omega)

end Bidual

end Shift

end
end CommutingLifts
