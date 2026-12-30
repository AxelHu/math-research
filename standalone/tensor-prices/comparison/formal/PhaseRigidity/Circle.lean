module

public import PhaseRigidity.Phase
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section

/-!
# From an arbitrary circle-valued quadratic to a field-valued polar form

The polarization is killed by the prime, even when the phase itself has
larger order. Over the prime field its additivity implies linearity.
-/

noncomputable section

namespace PhaseRigidity

variable {p : ℕ} [Fact p.Prime]
variable {X : Type*} [AddCommGroup X] [Module (ZMod p) X]

abbrev CirclePhase (p : ℕ) [Fact p.Prime] (X : Type*) [AddCommGroup X]
    [Module (ZMod p) X] := Phase (ZMod.toAddCircle (N := p)) X

def Biadditive (f : X → UnitAddCircle) : Prop :=
  ∀ x y z, polar f x (y+z) = polar f x y + polar f x z

theorem killed (f : X → UnitAddCircle) (h : Biadditive f) (x y : X) :
    p • polar f x y = 0 := by
  let u : X →+ UnitAddCircle := AddMonoidHom.mk' (polar f x) (h x)
  have he : p • y = 0 := by rw [← Nat.cast_smul_eq_nsmul (ZMod p),ZMod.natCast_self,zero_smul]
  change p • u y = 0
  rw [← map_nsmul,he,map_zero]

theorem polar_value (f : X → UnitAddCircle) (h : Biadditive f) (x y : X) :
    ∃ a : ZMod p, polar f x y = ZMod.toAddCircle a := by
  obtain ⟨m,_,hm⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos p)).mp (killed f h x y)
  refine ⟨m,?_⟩
  rw [ZMod.toAddCircle_natCast]
  simpa only [mul_one] using hm.symm

theorem prime_smul (u : X → ZMod p) (h : ∀ x y, u (x+y) = u x + u y)
    (a : ZMod p) (x : X) : u (a • x) = a • u x := by
  let g := AddMonoidHom.mk' u h
  change g (a • x) = a • g x
  rw [← ZMod.natCast_zmod_val a,Nat.cast_smul_eq_nsmul,Nat.cast_smul_eq_nsmul,map_nsmul]

theorem circle_phase_iff (f : X → UnitAddCircle) :
    Biadditive f ↔ ∃ q : CirclePhase p X, q.value = f := by
  constructor
  · intro h
    choose b hb using fun x y => polar_value (p := p) f h x y
    have hright (x y z : X) : b x (y+z) = b x y + b x z := by
      apply ZMod.toAddCircle_injective p
      rw [map_add,← hb,← hb,← hb,h x y z]
    have hsym (x y : X) : b x y = b y x := by
      apply ZMod.toAddCircle_injective p
      rw [← hb,← hb,polar_symm]
    have hleft (x y z : X) : b (x+y) z = b x z + b y z := by
      rw [hsym,hright,hsym z x,hsym z y]
    let v (x : X) : X →ₗ[ZMod p] ZMod p :=
      { toFun := b x
        map_add' := hright x
        map_smul' := prime_smul _ (hright x) }
    let B : X →ₗ[ZMod p] X →ₗ[ZMod p] ZMod p :=
      { toFun := v
        map_add' := fun x y => LinearMap.ext (fun z => hleft x y z)
        map_smul' := fun a x => LinearMap.ext (fun z =>
          prime_smul (fun y => b y z) (fun u w => hleft u w z) a x) }
    exact ⟨⟨f,B,hb⟩,rfl⟩
  rintro ⟨q,rfl⟩
  exact q.add_right

/-- The defect ratio of a multiplicative phase. -/
def ratio (f : X → Circle) (x y : X) : Circle := f (x+y) / (f x * f y)

theorem multiplicative_phase (f : X → Circle)
    (h : ∀ x y z, ratio f x (y+z) = ratio f x y * ratio f x z) :
    ∃ q : CirclePhase p X, ∀ x, AddCircle.toCircle (q.value x) = f x := by
  let e := AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
  let g (x : X) := e.symm (f x)
  have hg (x : X) : AddCircle.toCircle (g x) = f x := by
    rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
    exact e.apply_symm_apply (f x)
  have hp (x y : X) : AddCircle.toCircle (polar g x y) = ratio f x y := by
    simp only [polar,sub_eq_add_neg,AddCircle.toCircle_add,AddCircle.toCircle_neg,hg,ratio,
      div_eq_mul_inv,mul_inv,mul_assoc]
  have hbi : Biadditive g := by
    intro x y z
    apply AddCircle.injective_toCircle one_ne_zero
    rw [AddCircle.toCircle_add,hp,hp,hp,h]
  obtain ⟨q,hq⟩ := (circle_phase_iff (p := p) g).mp hbi
  exact ⟨q,fun x => by rw [hq,hg]⟩

end PhaseRigidity
