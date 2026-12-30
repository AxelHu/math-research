module

public import PriceLine.Code
public import Mathlib.Analysis.Complex.Basic

/-!
# Restoring the two words and replacing all middle copies

All statements refer to computational basis labels and coefficients.
The middle registers are left intact by the two encodings. They are
then replaced by independent tags using a permutation, with a controlled
correction at the last site. The coefficient identity holds before
summing, so no erasure or postselection is needed.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Line

variable (B : Type*) [Group B]

/-- With incoming tag b and stored letter z, keep b and forward b*z. -/
def relay : B × B ≃ B × B where
  toFun p := (p.2,p.2*p.1)
  invFun p := (p.1⁻¹*p.2,p.1)
  left_inv p := by simp
  right_inv p := by simp

/-- The last site uses the word to undo the right translation. -/
def correct (z : B) : B ≃ B := Equiv.mulRight z⁻¹

theorem relay_correct (z b : B) :
    ((relay B (z,b)).1,correct B z (relay B (z,b)).2) = (b,b) := by
  simp [relay,correct]

/-- For a product of middle alphabets the relay is coordinatewise.
No site needs access to another site's original letter or incoming tag. -/
theorem relay_local {ι : Type*} {D : ι → Type*} [∀ i, Group (D i)]
    (z b : ∀ i, D i) (i : ι) :
    ((relay (∀ i, D i) (z,b)).1 i,(relay (∀ i, D i) (z,b)).2 i) =
      relay (D i) (z i,b i) := rfl

variable {B} {C : Type*} [Group C] {n : ℕ} {A : Fin n → Type*}
variable [∀ i, Group (A i)] [∀ i, Finite (A i)] {l : ∀ i, C →* A i}

/-- The two sets of local reports can be computed from the same word.
The report at the first site of either order stays at that site. -/
def Separates.decoder (h : Separates l) : (∀ i, letters l i) ≃ C :=
  (Equiv.ofBijective (encode l) h.encode_bijective).symm

theorem Separates.decode (h : Separates l) (z : C) : h.decoder (encode l z) = z :=
  Equiv.symm_apply_apply (Equiv.ofBijective (encode l) h.encode_bijective) _

/-- Both complete words, the three copies of the independent tags, and
the output amplitude. The input amplitude is φ(z) times a common w. -/
def output (h : Separates l) (obs : C → B) (φ : C → ℂ) (w : ℂ) (z : C) (b : B) :
    (C × C) × (B × B × B) × ℂ :=
  let x := h.decoder (encode l z)
  let y := h.backward.decoder (encode (backward l) z)
  let r := relay B (obs z,b)
  ((x,y),(b,r.1,correct B (obs y) r.2),(φ x)⁻¹ * (φ z * w))

theorem output_eq (h : Separates l) (obs : C → B) {φ : C → ℂ}
    (hφ : ∀ z, ‖φ z‖ = 1) (w : ℂ) (z : C) (b : B) :
    output h obs φ w z b = ((z,z),(b,b,b),w) := by
  have hn : φ z ≠ 0 := norm_ne_zero_iff.mp ((hφ z).symm ▸ one_ne_zero)
  simp only [output,h.decode,h.backward.decode,relay_correct,inv_mul_cancel_left₀ hn]

/-- Equality of the two superpositions against any test on basis
labels. Taking w to be the reciprocal square root of |C| times |B|
gives the normalized state identity. -/
theorem output_sum [Fintype C] [Fintype B] (h : Separates l) (obs : C → B)
    {φ : C → ℂ} (hφ : ∀ z, ‖φ z‖ = 1) (w : ℂ)
    (test : (C × C) → (B × B × B) → ℂ) :
    (∑ z, ∑ b, (output h obs φ w z b).2.2 *
      test (output h obs φ w z b).1 (output h obs φ w z b).2.1) =
    ∑ z, ∑ b, w * test (z,z) (b,b,b) := by
  simp only [output_eq h obs hφ]

end PhasePrices.Line
