module
public import CommutingLifts.ModularDefectStep
public import CommutingLifts.CumulantsWeight
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Evaluation and first derivatives of a homogeneous transition matrix
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open MvPolynomial Matrix Cumulants.Degree

variable {K I J σ : Type*} [Field K] [Fintype I]

abbrev Pol (σ K : Type*) [Field K] := MvPolynomial σ K

def valAt (z : σ → K) (v : I → Pol σ K) : I → K := eval z ∘ v

def fiber (z : σ → K) (M : Matrix J I (Pol σ K)) : (I → K) →ₗ[K] (J → K) :=
  (M.map (eval z)).mulVecLin

omit [Fintype I] in
theorem valAt_C (z : σ → K) (v : I → K) :
    valAt z (fun i => C (v i)) = v := by
  ext
  simp [valAt]

omit [Fintype I] in
theorem valAt_sub (z : σ → K) (v w : I → Pol σ K) :
    valAt z (v - w) = valAt z v - valAt z w := by
  ext
  simp [valAt]

omit [Fintype I] in
theorem valAt_smul (z : σ → K) (r : Pol σ K) (v : I → Pol σ K) :
    valAt z (r • v) = eval z r • valAt z v := by
  ext
  simp [valAt]

theorem valAt_mulVec (z : σ → K) (M : Matrix J I (Pol σ K)) (v : I → Pol σ K) :
    valAt z (M *ᵥ v) = fiber z M (valAt z v) :=
  funext fun i => (eval z).map_mulVec _ _ i

def graded (a : I → ℕ) (b : J → ℕ) (r : ℕ) (M : Matrix J I (Pol σ K)) :=
  ∀ i j, slice (b i) (a j + r) (M i j) = M i j

variable {a : I → ℕ} {b : J → ℕ} {r k : ℕ} {M : Matrix J I (Pol σ K)}

theorem graded.map (hg : graded a b r M) (z : σ → K) (k : ℕ) :
    (window K a k).map (fiber z M) ≤ window K b (k+r) := by
  rintro _ ⟨v,hv,rfl⟩ i hi
  rw [fiber,mulVecLin_apply,mulVec,dotProduct]
  apply sum_eq_zero
  intro j _
  by_cases h : k ≤ a j
  · rw [hv j h,mul_zero]
  have hh := hg i j
  rw [slice,ite_eq_right (by omega),LinearMap.zero_apply] at hh
  rw [Matrix.map_apply,← hh,map_zero,zero_mul]

omit [Fintype I] in
theorem graded.constant (hg : graded a b r M) (i : J) (j : I) (t : σ)
    (hi : a j + r ≤ b i) : pderiv t (M i j) = 0 := by
  have e := hg i j
  rcases hi.eq_or_lt with h|h
  · rw [h,slice,ite_eq_left le_rfl, Nat.sub_self, homogeneousComponent_zero] at e
    conv_lhs => rw [← e]
    rw [pderiv_C]
  rw [slice,ite_eq_right (by omega),LinearMap.zero_apply] at e
  rw [← e,map_zero]

def jet (z : σ → K) (t : σ) (v : I → Pol σ K) :=
  valAt z (fun i => pderiv t (v i))

theorem jet_mulVec (z : σ → K) (t : σ) (M : Matrix J I (Pol σ K)) (v : I → Pol σ K) :
    jet z t (M *ᵥ v) =
      fiber z (M.map (pderiv t)) (valAt z v) + fiber z M (jet z t v) := by
  funext i
  simp only [jet, valAt, Function.comp_apply,fiber,mulVecLin_apply, Pi.add_apply,
    mulVec,dotProduct,Matrix.map_apply,map_sum,pderiv_mul,map_add,map_mul,sum_add_distrib]

theorem graded.jet (hg : graded a b r M) (z : σ → K) (t : σ) {v : I → K}
    (hv : v ∈ window K a k) {m : ℕ} (hm : k+r ≤ m+1) :
    ModularDefect.jet z t (M *ᵥ (fun i => C (v i))) ∈ window K b m := by
  rw [jet_mulVec,valAt_C]
  have h : ModularDefect.jet (σ := σ) z t (fun i => C (v i)) = 0 := by
    ext
    simp [ModularDefect.jet,valAt]
  rw [h,map_zero,add_zero]
  intro i hi
  rw [fiber,mulVecLin_apply,mulVec,dotProduct]
  apply sum_eq_zero
  intro j _
  by_cases e : k ≤ a j
  · rw [hv j e,mul_zero]
  rw [Matrix.map_apply,Matrix.map_apply,hg.constant i j t (by omega),map_zero,zero_mul]

end ModularDefect

end
end CommutingLifts
