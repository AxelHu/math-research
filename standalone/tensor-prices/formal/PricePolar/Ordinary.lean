module

public import PricePolar.Low
public import Mathlib.Topology.Instances.AddCircle.Real

/-! Over the circle the remaining quadratic really is a prime-field quadratic, with no oddness assumption. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Polar

open AddMonoidAlgebra

variable {p : ℕ} [hp : Fact p.Prime]
variable {G : Type*} [AddCommGroup G] [Module (ZMod p) G]


theorem lift_bilinear (B : G →+ G →+ UnitAddCircle) :
    ∃ Q : G →ₗ[ZMod p] G →ₗ[ZMod p] ZMod p,
      ∀ x y, ZMod.toAddCircle (Q x y) = B x y := by
  have hh (x y : G) : ∃ a : ZMod p, ZMod.toAddCircle a = B x y := by
    have he : p • B x y = 0 := by
      rw [← map_nsmul,← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul,map_zero]
    obtain ⟨m,_,hm⟩ := (AddCircle.nsmul_eq_zero_iff hp.out.pos).mp he
    exact ⟨m,by rw [ZMod.toAddCircle_natCast]; simpa using hm⟩
  choose q hq using hh
  have ha (x y z : G) : q (x+y) z = q x z + q y z := by
    apply ZMod.toAddCircle_injective p
    simp only [hq,map_add,AddMonoidHom.add_apply]
  have hb (x y z : G) : q x (y+z) = q x y + q x z := by
    apply ZMod.toAddCircle_injective p
    simp only [hq,map_add]
  refine ⟨LinearMap.mk₂ (ZMod p) q ha ?_ hb ?_,hq⟩
  · intro a x y
    obtain ⟨m,rfl⟩ : ∃ m : ℕ, (m : ZMod p) = a := ⟨a.val,ZMod.natCast_zmod_val _⟩
    rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]
    exact map_nsmul (AddMonoidHom.mk' (fun w => q w y) (fun r s => ha r s y)) m x
  · intro a x y
    obtain ⟨m,rfl⟩ : ∃ m : ℕ, (m : ZMod p) = a := ⟨a.val,ZMod.natCast_zmod_val _⟩
    rw [Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul]
    exact map_nsmul (AddMonoidHom.mk' (q x) (hb x)) m y

def roots (Q : G →ₗ[ZMod p] G →ₗ[ZMod p] ZMod p) (x : G) : UnitAddCircle :=
  ZMod.toAddCircle (Q x x)

def biChar (Q : G →ₗ[ZMod p] G →ₗ[ZMod p] ZMod p) : G →+ G →+ UnitAddCircle :=
  AddMonoidHom.mk' (fun x => ZMod.toAddCircle.comp (Q x).toAddMonoidHom)
    (by intro x y; ext z; simp)

variable {ι : Type*} [Fintype ι] [Nonempty ι] [Fintype G]

theorem quadratic_iff (L : ι → G →ₗ[ZMod p] ZMod p)
    (hs : Function.Injective (LinearMap.pi L)) (f : G → UnitAddCircle) :
    Local (fun i => axes 3 (L i).toAddMonoidHom) (dd 3 f) ↔
      ∃ Q : G →ₗ[ZMod p] G →ₗ[ZMod p] ZMod p,
        Local (fun i => (L i).toAddMonoidHom) (f - roots Q) := by
  rw [third_iff L hs]
  constructor
  · rintro ⟨B,hB⟩
    obtain ⟨Q,hQ⟩ := lift_bilinear (p := p) B
    exact ⟨Q,by rw [show roots Q = diag B from funext fun x => hQ x x]; exact hB⟩
  · rintro ⟨Q,hQ⟩
    exact ⟨biChar Q,hQ⟩

end PhasePrices.Polar
