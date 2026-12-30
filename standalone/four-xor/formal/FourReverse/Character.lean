module

public import FourReverse.Central

@[expose] public section

noncomputable section

namespace FourReverse

open FourGame

open Equiv

section Characters

variable {A X : Type*} [AddCommGroup A]

/-- Extend the scalar character seen by one vector to the whole abelian
group of multipliers. This does not require a common eigenbasis. -/
theorem extend_phase (x : X) (op : A → Perm X)
    (h0 : op 0 = 1) (ha : ∀ a b, op (a+b) = op a * op b)
    (f : Angle →+ A) (hf : Function.Injective fun t => op (f t) x) :
    ∃ χ : A →+ Angle, ∀ a t, op a x = op (f t) x → χ a = t := by
  let g : A × Angle →+ A := AddMonoidHom.fst _ _ - f.comp (AddMonoidHom.snd _ _)
  have gh (a t) : op (g (a,t)) x = x ↔ op a x = op (f t) x := by
    rw [← (op (f t)).injective.eq_iff, ← Perm.mul_apply, ← ha]
    change op (f t + (a - f t)) x = op (f t) x ↔ _
    rw [show f t + (a - f t) = a by abel]
  let S : AddSubgroup (A × Angle) := {
    carrier := {p | op (g p) x = x}
    zero_mem' := by change op (g 0) x = x; rw [map_zero, h0]; rfl
    add_mem' := by
      intro a b h k
      change op (g a) x = x at h
      change op (g b) x = x at k
      change op (g (a+b)) x = x
      rw [map_add, ha, Perm.mul_apply, k, h]
    neg_mem' := by
      intro a h
      change op (g a) x = x at h
      change op (g (-a)) x = x
      apply (op (g a)).injective
      rw [← Perm.mul_apply, ← ha, map_neg, add_neg_cancel, h0, h]
      rfl
  }
  let j := (AddMonoidHom.fst A Angle).comp S.subtype
  let t := (AddMonoidHom.snd A Angle).comp S.subtype
  have hj : Function.Injective j := by
    rintro ⟨⟨a,u⟩,hu⟩ ⟨⟨b,v⟩,hv⟩ he
    change a = b at he
    subst b
    have ht : u = v := hf (((gh a u).mp hu).symm.trans ((gh a v).mp hv))
    subst v
    rfl
  obtain ⟨χ,hχ⟩ := (Module.Baer.of_isDivisibleBy Angle).extension_property
    j.toIntLinearMap hj t.toIntLinearMap
  exact ⟨χ.toAddMonoidHom,fun a b h =>
    LinearMap.congr_fun hχ (⟨(a,b),(gh a b).mpr h⟩ : S)⟩

end Characters

end FourReverse
