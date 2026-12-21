import RestrictionMoments.Excision

/-!
# Embedding a positive frequency set into its signed alphabet
-/

namespace RestrictionMoments

noncomputable section
open Finset SemigroupLimits
open scoped ComplexConjugate

variable {s : Finset ℤ} {S : Set ℤ}

def signedSet (S : Set ℤ) : Set ℤ := {k | k = 0 ∨ k ∈ S ∨ -k ∈ S}

def signKey (s : Finset ℤ) (i : Bool × ↥s) : ℤ :=
  if i.1 then i.2.val else -i.2.val

def flipKey (s : Finset ℤ) (i : Bool × ↥s) : Bool × ↥s :=
  (!i.1, i.2)

def signValue (w : ↥s → ℂ) (i : Bool × ↥s) : ℂ :=
  (2 : ℂ)⁻¹ * if i.1 then w i.2 else conj (w i.2)

theorem signed_mem (hs : (s : Set ℤ) ⊆ S) (i : Bool × ↥s) : signKey s i ∈ signedSet S := by
  have h := hs i.2.property
  unfold signKey
  split
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (by simpa only [neg_neg] using h))

theorem signKey_nonzero (hs : ∀ k ∈ s, 0 < k) (i : Bool × ↥s) : signKey s i ≠ 0 := by
  have h := hs _ i.2.property
  unfold signKey
  split <;> omega

theorem signKey_injective (hs : ∀ k ∈ s, 0 < k) : Function.Injective (signKey s) := by
  rintro ⟨i,a⟩ ⟨j,b⟩ he
  have ha := hs _ a.property
  have hb := hs _ b.property
  cases i <;> cases j <;> simp only [signKey, if_true, Bool.false_eq_true, if_false] at he
  · exact Prod.ext rfl (Subtype.ext (neg_inj.mp he))
  · omega
  · omega
  · exact Prod.ext rfl (Subtype.ext he)

theorem negate_sign (i : Bool × ↥s) : signKey s (flipKey s i) = -signKey s i := by
  rcases i with ⟨i,a⟩
  cases i <;> simp [signKey, flipKey]

theorem sign_norm (w : ↥s → ℂ) (i : Bool × ↥s) : ‖signValue w i‖ = ‖w i.2‖ / 2 := by
  rw [signValue, norm_mul, norm_inv, show ‖(2:ℂ)‖ = (2:ℝ) by norm_num]
  split
  · ring
  · rw [Complex.norm_conj]
    ring

theorem sign_square {w : ↥s → ℂ} (hw : (∑ i, ‖w i‖^2) = 1) :
    (∑ i, ‖signValue w i‖^2) = 1/2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [sign_norm, div_pow, ← sum_div, hw]
  norm_num

theorem signed_poly (w : ↥s → ℂ) :
    poly (signKey s) (signValue w) =
      (2 : ℂ)⁻¹ • (poly (fun i : ↥s => i.val) w + star (poly (fun i : ↥s => i.val) w)) := by
  have hadd (f g : Wave) : (2 : ℂ)⁻¹ • (f+g) = (2 : ℂ)⁻¹ • f + (2 : ℂ)⁻¹ • g := by
    ext x
    exact mul_add _ (f x) (g x)
  unfold poly
  rw [Fintype.sum_prod_type, Fintype.sum_bool, star_sum, hadd, smul_sum, smul_sum]
  simp only [signValue, signKey, if_true, Bool.false_eq_true, if_false,
    term, star_smul, Complex.star_def, star_fourier, smul_smul]

theorem sign_real (w : ↥s → ℂ) (x : Point) :
    poly (signKey s) (signValue w) x =
      ((poly (fun i : ↥s => i.val) w x).re : ℂ) := by
  rw [signed_poly, ContinuousMap.smul_apply, ContinuousMap.add_apply, smul_eq_mul,
    ContinuousMap.star_apply, Complex.star_def, Complex.add_conj]
  push_cast
  ring

end
end RestrictionMoments
