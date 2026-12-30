module
public import CommutingLifts.CharacteristicTwo
public import Mathlib.Algebra.Field.ZMod

/-!
# The case of reduction modulo two
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix

/-- The usual map modulo p. -/
def modPrime (p : ℕ) : ZMod (p^2) →+* ZMod p :=
  ZMod.castHom (by rw [sq]; exact dvd_mul_right _ _) _

theorem modPrime_extension (p : ℕ) [Fact p.Prime] : Thickening (modPrime p) where
  onto := ZMod.castHom_surjective _
  sqzero x y hx hy := by
    have hd (a : ZMod (p^2)) (ha : modPrime p a = 0) : p ∣ a.val := by
      rw [← ZMod.natCast_eq_zero_iff,← map_natCast (modPrime p),ZMod.natCast_zmod_val,ha]
    have h : p ^ 2 ∣ x.val * y.val := by
      simpa only [← sq] using mul_dvd_mul (hd x hx) (hd y hy)
    simpa only [Nat.cast_mul,ZMod.natCast_zmod_val] using (ZMod.natCast_eq_zero_iff _ _).mpr h

/-- The prime-field statement, written without triple notation. -/
theorem lift_mod_four {I : Type*} [Fintype I] (A B C : Matrix I I (ZMod 2))
    (hab : Commute A B) (hbc : Commute B C) (hca : Commute C A) :
    ∃ X Y Z : Matrix I I (ZMod 4),
      X.map (modPrime 2) = A ∧ Y.map (modPrime 2) = B ∧ Z.map (modPrime 2) = C ∧
      Commute X Y ∧ Commute Y Z ∧ Commute Z X := by
  obtain ⟨⟨X,Y,Z⟩,h,hc⟩ := lift_three (modPrime_extension 2) (A := (A,B,C)) ⟨hbc,hca,hab⟩
  exact ⟨X,Y,Z,congrArg Prod.fst h,congrArg (fun u => u.2.1) h,congrArg (fun u => u.2.2) h,
    hc.2.2,hc.1,hc.2.1⟩

end
end CommutingLifts
