module
public import CommutingLifts.FusionCartierLines
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.LinearAlgebra.BilinearMap

/-!
# Short sum roots follow from long roots by bilinear polarization
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCartier

open Finset
open scoped Classical

open Polynomial
variable {K M V : Type*} [Field K] [AddCommGroup M] [Module K M]
    [AddCommGroup V] [Module K V]

variable {f : M → K} {v w : M} {r s : ℕ}

theorem DegreeAt.smul (h : DegreeAt f v r) (c : K) : DegreeAt f (c • v) r := by
  intro x
  obtain ⟨p, hp, he⟩ := h x
  refine ⟨p.comp (C c * X), ?_, ?_⟩
  · refine natDegree_comp_le.trans ?_
    have h1 := natDegree_C_mul_le c X
    rw [natDegree_X] at h1
    exact (Nat.mul_le_mul hp h1).trans (by simp)
  intro t
  rw [smul_smul, he, eval_comp, eval_mul, eval_C, eval_X, mul_comm]

theorem DegreeAt.add [CharZero K] (hv : DegreeAt f v r) (hw : DegreeAt f w s)
    (hf : PolynomialLines f) : DegreeAt f (v+w) (r+s) :=
  degree_of_delta hf (delta_add hv.delta hw.delta)

theorem DegreeAt.mono (h : DegreeAt f v r) (hle : r ≤ s) : DegreeAt f v s := by
  intro x
  obtain ⟨p,hp,he⟩ := h x
  exact ⟨p,hp.trans hle,he⟩

variable (B : V →ₗ[K] V →ₗ[K] M)

/-- B may include any linear projection of the tensor product. -/
theorem polarization_identity (a b : V) {t : K} (ht : t ≠ 0) :
    B a b + B b a + t • B a a =
    t⁻¹ • B (t • a + b) (t • a + b) + (-t⁻¹) • B b b := by
  rw [neg_smul, ← sub_eq_add_neg, ← smul_sub]
  have he : B (t • a + b) (t • a + b) - B b b =
      t • (B a b + B b a + t • B a a) := by
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_add]
    abel
  rw [he,inv_smul_smul₀ ht]

theorem degree_polarization [CharZero K] (hf : PolynomialLines f) (a b : V)
    (ha : ∀ t : K, DegreeAt f (B (t • a + b) (t • a + b)) r)
    (hb : DegreeAt f (B b b) s) :
    DegreeAt f (B a b + B b a) (r+s) := by
  apply degree_specialize hf (w := B a a)
  intro t ht
  rw [polarization_identity B a b ht]
  exact ((ha t).smul t⁻¹).add (hb.smul (-t⁻¹)) hf

/-- The long-root tests on two nested tails imply the short sum-root test.
The conclusion uses the minimum of the two sums, as in the presentation. -/
theorem short_sum_redundant [CharZero K] (hf : PolynomialLines f)
    (U W : Submodule K V) (hw : W ≤ U) (a b : V) (ha : a ∈ U) (hb : b ∈ W)
    {A₁ A₂ B₁ B₂ : ℕ}
    (hr : ∀ x ∈ U, DegreeAt f (B x x) (min A₁ B₁))
    (hs : ∀ x ∈ W, DegreeAt f (B x x) (min A₂ B₂)) :
    DegreeAt f (B a b + B b a) (min (A₁+A₂) (B₁+B₂)) := by
  refine (degree_polarization B hf a b (r := min A₁ B₁) ?_ (hs b hb)).mono ?_
  · intro t
    exact hr _ (U.add_mem (U.smul_mem _ ha) (hw hb))
  omega

end FusionCartier

end
end CommutingLifts
