module

public import FourReverse.Normalize

@[expose] public section

noncomputable section

namespace FourReverse

open FourGame


open Equiv FourClasses

variable {E G : Type*} [AddCommGroup E] [Module ℂ E]
  [AddCommGroup G] {D : Diagonal G} {s : G × G → Angle}

/-- The state equation makes sense on any complex vector space. No Hilbert
space assumptions are needed for this direction of the classification. -/
def CommutingEigen (D : Diagonal G) (s : G × G → Angle)
    (E : Type*) [AddCommGroup E] [Module ℂ E] : Prop :=
  ∃ (ψ : E) (O : I → G → E →ₗ[ℂ] E),
    ψ ≠ 0 ∧
    (∀ i x, Function.Involutive (O i x)) ∧
    (∀ (i j : I), i ≠ j → ∀ x y, Function.Commute (O i x) (O j y)) ∧
    ∀ z : G × G, O 0 z.1 (O 1 z.2 (O 2 (D.u z) (O 3 (D.v z) ψ))) = cis (s z) • ψ

def phaseAction (E : Type*) [AddCommGroup E] [Module ℂ E] (a : Angle) : Perm E where
  toFun v := cis a • v
  invFun v := cis (-a) • v
  left_inv v := by dsimp only; rw [smul_smul, ← cis_add, neg_add_cancel, cis_zero, one_smul]
  right_inv v := by dsimp only; rw [smul_smul, ← cis_add, add_neg_cancel, cis_zero, one_smul]

lemma phase_zero : phaseAction E 0 = 1 := by
  apply Perm.ext
  intro x
  change cis 0 • x = x
  rw [cis_zero, one_smul]

lemma phase_add (a b : Angle) :
    phaseAction E (a+b) = phaseAction E a * phaseAction E b := by
  apply Perm.ext
  intro x
  change cis (a+b) • x = cis a • cis b • x
  rw [cis_add, mul_smul]

lemma phase_faithful {ψ : E} (hψ : ψ ≠ 0) :
    Function.Injective (fun a => phaseAction E a ψ) := by
  intro a b he
  have he' : cis a = cis b := (smul_left_injective ℂ hψ) he
  exact AddCircle.injective_toCircle one_ne_zero (Circle.coe_injective he')

theorem of_commuting [Finite G] (hc : CommutingEigen D s E) :
    ∃ A, Represents D A s := by
  obtain ⟨ψ,O,hψ,hi,hcomm,hwin⟩ := hc
  let A (i : I) (x : G) : Perm E := ⟨O i x,O i x,hi i x,hi i x⟩
  have hsep {i j : I} (h : i ≠ j) (x y : G) : Commute (A i x) (A j y) :=
    Perm.ext (hcomm i j h x y)
  have hp (t : Angle) (i : I) (x : G) : Commute (phaseAction E t) (A i x) :=
    Perm.ext fun v => (map_smul (O i x) (cis t) v).symm
  let R := normalize (L := D.questions) (s := s) ψ (phaseAction E)
    phase_zero phase_add (phase_faithful hψ) A hsep hp (fun z => hwin z)
  exact from_normalized R

/-- Every commuting solution of the binary state equation yields
an explicit finite tensor-product strategy with the Born rule. -/
theorem finite_of_commuting [Fintype G] (hc : CommutingEigen D s E)
    (hs : ∀ x, s x + s x = 0) :
    ∃ A, Represents D A s ∧
      PerfectFor (Bool × Fin (least D A).sqrt) D.questions (fun x => cis (s x)) := by
  obtain ⟨A,hA⟩ := of_commuting hc
  exact ⟨A,hA,hA.optimal hs⟩

end FourReverse
