module
public import CommutingLifts.ThreeLaneCount
public import CommutingLifts.ThreeLaneEliminate

/-!
# Anchor translations by regular cancellation, before specializing to a set of colours
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ThreeLane

open Finset
open scoped Classical

namespace Anchors

variable {M : Type*} [CommMonoid M] {A B F D T G J K H L : M}

/-- Long row. The other two quantities are the moving quotients
D=F/A and T=B/A. -/
theorem long (ha : IsLeftRegular A) (hf : F = A * D) (hb : B = A * T) (H Z K : M) :
    (D ∣ H * T ↔ F ∣ H * B) ∧
    (D ∣ H * Z ↔ F ∣ H * A * Z) ∧
    (T ∣ D * Z ↔ B ∣ F * Z) ∧
    (K ∣ D ↔ K * A ∣ F) := by
  subst F B
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mul_left_comm H A, ha.dvd_cancel_left]
  · rw [mul_comm H A, mul_assoc A H, ha.dvd_cancel_left]
  · rw [mul_assoc, ha.dvd_cancel_left]
  · rw [mul_comm K A, ha.dvd_cancel_left]

theorem short_cap (hf : IsLeftRegular F) (hh : IsLeftRegular H)
    (hd : F * D = B * G) (hg : G = L * H) (Z : M) :
    D ∣ H * Z ↔ B * L ∣ F * Z := by
  rw [← hf.dvd_cancel_left, hd, hg, ← mul_assoc B, mul_comm (B * L), mul_left_comm F,
    hh.dvd_cancel_left]

/-- Short row. B=A*T, G=J*K and F*D=B*G. For k=0 take H=K, L=J,
and for positive k take H=1, L=G. The symbol Z may be any power. -/
theorem short (hf : IsLeftRegular F) (ht : IsLeftRegular T)
    (hk : IsLeftRegular K) (hh : IsLeftRegular H)
    (hb : B = A * T) (hd : F * D = B * G) (hg : G = L * H) (hj : G = J * K) (Z : M) :
    (D ∣ H * T ↔ A * L ∣ F) ∧
    (D ∣ H * Z ↔ B * L ∣ F * Z) ∧
    (T ∣ D * Z ↔ F ∣ A * G * Z) ∧
    (K ∣ D ↔ F ∣ B * J) := by
  refine ⟨?_, short_cap hf hh hd hg Z, ?_, ?_⟩
  · rw [short_cap hf hh hd hg, hb, mul_comm A T, mul_assoc, mul_comm F T, ht.dvd_cancel_left]
  · rw [← hf.dvd_cancel_left, ← mul_assoc, hd, hb, mul_comm A T, mul_assoc,
      mul_comm F T, mul_assoc T A, ht.dvd_cancel_left, mul_assoc]
  · rw [← hf.dvd_cancel_left, hd, hj, ← mul_assoc B, mul_comm F K,
      mul_comm (B * J), hk.dvd_cancel_left]

end Anchors

end ThreeLane

end
end CommutingLifts
