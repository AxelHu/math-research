module
public import CommutingLifts.CharacteristicTwo
public import Mathlib.RingTheory.WittVector.Truncated
public import Mathlib.RingTheory.WittVector.Identities

/-!
# Application to length-two Witt vectors
-/

@[expose] public section

namespace CommutingLifts
noncomputable section


open WittVector

/-- Length two, over the specified commutative ring. -/
abbrev WTwo (p : ℕ) [Fact p.Prime] (K : Type*) [CommRing K] := TruncatedWittVector p 2 K

def residue (p : ℕ) [Fact p.Prime] (K : Type*) [CommRing K] : WTwo p K →+* K where
  toFun := TruncatedWittVector.coeff 0
  map_zero' := TruncatedWittVector.coeff_zero _ _ _ _
  map_one' := one_coeff_zero _ _
  map_add' x y := add_coeff_zero x.out y.out
  map_mul' x y := mul_coeff_zero x.out y.out

variable {K : Type*} [Field K] {p : ℕ} [hp : Fact p.Prime]

private lemma as_shift {x : WittVector p K} (hx : x.coeff 0 = 0) :
    ∃ w, verschiebung w = x := by
  refine ⟨WittVector.mk p (fun i => x.coeff (i+1)),?_⟩
  ext i
  cases i with
  | zero => exact hx.symm
  | succ i => rfl

lemma witt_extension (p : ℕ) [hp : Fact p.Prime] (K : Type*) [Field K] [CharP K p] :
    Thickening (residue p K) where
  onto u := ⟨TruncatedWittVector.mk p (fun _ => u),rfl⟩
  sqzero x y hx hy := by
    have hx' : x.out.coeff 0 = 0 := hx
    have hy' : y.out.coeff 0 = 0 := hy
    obtain ⟨w,hw⟩ := as_shift hx'
    apply TruncatedWittVector.ext
    rw [Fin.forall_fin_two]
    constructor
    · change (x.out * y.out).coeff 0 = (0 : WittVector p K).coeff 0
      rw [mul_coeff_zero,hx',zero_mul,zero_coeff]
    · change (x.out * y.out).coeff (0+1) = (0 : WittVector p K).coeff (0+1)
      rw [← hw,← verschiebung_mul_frobenius,verschiebung_coeff_add_one,
        mul_coeff_zero,coeff_frobenius_charP,hy',zero_pow hp.out.ne_zero,mul_zero,zero_coeff]

theorem lift_witt [CharP K 2] {I : Type*} [Fintype I] {A : Triple I K}
    (h : IsCommuting A) : HasLift (residue 2 K) A :=
  lift_three (witt_extension 2 K) h

end
end CommutingLifts
