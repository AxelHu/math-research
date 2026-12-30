module
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.FieldTheory.Finite.Basic

/-!
# A square integer array invertible in every characteristic
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Plane
open Finset

/-- Integer synthesis of arbitrary output coordinates from independence
modulo every prime. -/
theorem integral_coordinates {α β : Type*} [Fintype α] [Fintype β]
    (hcard : Fintype.card α = Fintype.card β) (U : α → β → ℤ)
    (h : ∀ (p : ℕ) [Fact p.Prime] (c : α → ZMod p),
      (∀ b : β, ∑ a, c a * (U a b : ZMod p) = 0) → c = 0) (v : β → ℤ) :
    ∃ c : α → ℤ, ∀ b : β, ∑ a, c a * U a b = v b := by
  classical
  let f := Fintype.equivOfCardEq hcard
  let M : Matrix α α ℤ := Matrix.of fun i j => U j (f i)
  have hu : IsUnit M.det := by
    rw [Int.isUnit_iff_natAbs_eq]
    by_contra hd
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd hd
    let : Fact p.Prime := ⟨hp⟩
    let g := Int.castRingHom (ZMod p)
    have hz : g M.det = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd M.det p).mpr (Int.natCast_dvd.mpr hpd)
    rw [RingHom.map_det] at hz
    obtain ⟨c,hc,hz⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    apply hc
    apply h p
    intro b
    obtain ⟨i,rfl⟩ := f.surjective b
    have hw := congrFun hz i
    simpa only [Matrix.mulVec, dotProduct, Pi.zero_apply, RingHom.mapMatrix_apply,
      Matrix.map_apply, M, Matrix.of_apply, g, Int.coe_castRingHom, mul_comm] using hw
  refine ⟨M⁻¹.mulVec (v ∘ f), ?_⟩
  intro b
  obtain ⟨i,rfl⟩ := f.surjective b
  have hm : M.mulVec (M⁻¹.mulVec (v ∘ f)) = v ∘ f := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  have he := congrFun hm i
  change (∑ j, M i j * M⁻¹.mulVec (v ∘ f) j) = v (f i) at he
  exact (sum_congr rfl (fun j _ => mul_comm _ (U j (f i)))).trans he

end Plane

end
end CommutingLifts
