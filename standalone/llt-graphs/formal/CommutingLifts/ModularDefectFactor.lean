module
public import CommutingLifts.ModularDefectJet
public import CommutingLifts.ModularDefectPositive

/-!
# Differentiating a matrix factorization gives exactness at every cutoff
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open MvPolynomial Matrix

variable {K I J σ : Type*} [Field K] [Fintype I] [Fintype J]
    {x : Pol σ K} {A : Matrix I J (Pol σ K)} {B : Matrix J I (Pol σ K)}

def Factors (A : Matrix I J (Pol σ K)) (B : Matrix J I (Pol σ K)) (x : Pol σ K) :=
  ∀ v, A *ᵥ B *ᵥ v = x • v

theorem Factors.zero (f : Factors A B x) {z : σ → K} (h : eval z x = 0) (v : I → K) :
    fiber z A (fiber z B v) = 0 := by
  have e := congrArg (valAt z) (f (fun i => C (v i)))
  rwa [valAt_mulVec,valAt_mulVec,valAt_smul,valAt_C,h,zero_smul] at e

theorem Factors.contract (f : Factors A B x) {z : σ → K} {t : σ}
    (ht : pderiv t x = 1) {v : I → K} (hv : fiber z B v = 0) :
    fiber z A (jet z t (B *ᵥ (fun i => C (v i)))) = v := by
  have e := congrArg (jet z t) (f (fun i => C (v i)))
  rw [jet_mulVec,valAt_mulVec,valAt_C,hv,map_zero,zero_add] at e
  rw [e]
  ext
  simp [jet,valAt,ht]

theorem cut {a : I → ℕ} {b : J → ℕ} {r s : ℕ}
    (gA : graded b a s A) (gB : graded a b r B) (hrs : r+s=1)
    (f : Factors A B x) (g : Factors B A x) {z : σ → K}
    (h : eval z x = 0) {t : σ} (ht : pderiv t x = 1) (k : ℕ) :
    window K a (k+s) ⊓ LinearMap.ker (fiber z B) =
      (window K b k).map (fiber z A) := by
  apply le_antisymm
  · intro v hv
    exact ⟨_,gB.jet z t hv.1 (by omega),f.contract ht hv.2⟩
  · apply le_inf (gA.map z k)
    rintro _ ⟨v,_,rfl⟩
    exact g.zero h v

def atPoint {a : I → ℕ} {b : J → ℕ}
    (gA : graded b a 0 A) (gB : graded a b 1 B)
    (f : Factors A B x) (g : Factors B A x) {z : σ → K}
    (h : eval z x = 0) {t : σ} (ht : pderiv t x = 1) : Step K a b where
  back := fiber z A
  up := fiber z B
  into_back := gA.map z
  into_up := gB.map z
  exact_up := cut gA gB rfl f g h ht
  exact_back := cut gB gA rfl g f h ht

end ModularDefect

end
end CommutingLifts
