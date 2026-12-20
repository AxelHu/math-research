import HolomorphicOverlaps.PlaneConnect

/-!
# Turning endpoint consistency on an event into actual label maps
-/

noncomputable section
namespace HolomorphicOverlaps.History
open Relation

variable {I X Y : Type*} {E : I → Prop} {p : I → X} {f : I → Y}

theorem factor [Nonempty Y] (E : I → Prop) (p : I → X) (f : I → Y)
    (h : ∀ i, E i → ∀ j, E j → p i = p j → f i = f j) :
    ∃ g : X → Y, ∀ i, E i → g (p i) = f i := by
  classical
  let present (x : X) := ∃ j, E j ∧ p j = x
  let g (x : X) := if h : present x then f h.choose else Classical.arbitrary Y
  refine ⟨g, ?_⟩
  intro i hi
  have h₁ : present (p i) := ⟨i, hi, rfl⟩
  rw [show g (p i) = f h₁.choose from dif_pos h₁]
  exact h _ h₁.choose_spec.1 _ hi h₁.choose_spec.2

lemma components {R : I → I → Prop} (h : Symmetric R) :
    ∃ label : I → I, ∀ i j, label i = label j ↔ ReflTransGen R i j := by
  let s : Setoid I := ⟨ReflTransGen R, fun _ => .refl,
    fun h' => ReflTransGen.symmetric h h', fun h₁ h₂ => h₁.trans h₂⟩
  let q : I → Quotient s := Quotient.mk s
  refine ⟨fun i => (q i).out, ?_⟩
  intro i j
  constructor
  · intro he
    have he' := congrArg q he
    have h₁ (i : I) : q (q i).out = q i := Quotient.out_eq _
    rw [h₁, h₁] at he'
    exact Quotient.exact he'
  · intro hp
    have he : q i = q j := Quotient.sound hp
    exact congrArg Quotient.out he

end HolomorphicOverlaps.History
