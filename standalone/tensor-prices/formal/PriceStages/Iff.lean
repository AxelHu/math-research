module

public import PriceStages.Necessary

/-! A single condition equivalent to realizability of a finite profile. -/

@[expose] public section
noncomputable section
namespace PhasePrices.Stages

open PhasePrices.Polar PhasePrices.Fiber PhasePrices.Spectrum PhasePrices.Attain Finset
open scoped Classical

variable {p a m n b r : ℕ} [hp : Fact p.Prime] [NeZero a]
variable {K : Type*} [Field K] [Fintype K] [CharP K p]
variable {V : Type*} [AddCommGroup V] [Module K V] [Fintype V]
variable {ι : Type*} [Fintype ι] [Nonempty ι] {L : ι → V →ₗ[K] K}
variable {f : (Fin m → V) → UnitAddCircle} {h : ℕ → ℕ}
local notation "U" => Fiber.readings L m


omit [Fintype K] hp [CharP K p] in
theorem separates {X : Type*} [Fintype X] {S : Finset (X → K)} (hS : Frame S) :
    Function.Injective (fun x (i : S) => Attain.row i.val x) := by
  intro x y he
  funext t
  obtain ⟨i,z,hi⟩ := hS.basis_readout t
  change (LinearMap.proj t : (X → K) →ₗ[K] K) x = (LinearMap.proj t : (X → K) →ₗ[K] K) y
  rw [hi,LinearMap.smul_apply,LinearMap.smul_apply]
  exact congrArg (z • ·) (congrFun he i)

/-- Arbitrary phases and phases killed by p have the same finite profiles,
even on restricting the realizing systems to those with a star of readouts. -/
theorem finite_profiles (ha : Fintype.card K = p^a) (hm : 0 < m) :
    Staircase p a m h ↔
      ∃ (X : Type) (_ : Fintype X) (S : Finset (X → K)),
        2 ≤ Fintype.card X ∧ Frame S ∧ Supports S p m h := by
  constructor
  · rintro ⟨R,hr⟩
    obtain ⟨X,hX,S,hx,hS,ht⟩ := staircase_universal ha R
    exact ⟨X,hX,S,hx,hS,ht m h hm hr⟩
  rintro ⟨X,hX,S,hx,hS,f,_,hf⟩
  obtain ⟨t⟩ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨i,_⟩ := hS.basis_readout t
  let _ : Nonempty S := ⟨i⟩
  exact ⟨_,necessary ha (separates hS) hf⟩

end PhasePrices.Stages
