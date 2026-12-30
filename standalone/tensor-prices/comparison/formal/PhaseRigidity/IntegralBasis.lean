module

public import PhaseRigidity.Residual
public import Mathlib.LinearAlgebra.FreeModule.PID

@[expose] public section

/-!
# Finite coordinates for the integral tests

The kernel is taken over the integers before evaluation in the prime
field. Any integral basis suffices. Reducing the incidence matrix first
would in general test a different relation space.
-/

noncomputable section

namespace PhaseRigidity

open PhaseDetection.Local

section Lattice

variable {J X D F : Type*} [Fintype X] [DecidableEq D] [Field F]
variable (R : J → X → D)

def lattice : Submodule ℤ (X → ℤ) := LinearMap.ker (weighted (incidence R))

abbrev TestIndex := Module.Free.ChooseBasisIndex ℤ (lattice R)

def integralTest (i : TestIndex R) : Tests R := Module.Free.chooseBasis ℤ (lattice R) i

theorem test_card : Fintype.card (TestIndex R) ≤ Fintype.card X := by
  rw [← Module.finrank_eq_card_basis (Module.Free.chooseBasis ℤ (lattice R)),
    ← Module.finrank_pi ℤ (ι := X)]
  exact (lattice R).finrank_le

theorem entry_basis (b : X → F) :
    (∀ z : Tests R, entry R b z = 0) ↔
    ∀ i : TestIndex R, entry R b (integralTest R i) = 0 := by
  refine ⟨fun h i => h _,fun h z => ?_⟩
  have he : (weighted b).comp (lattice R).subtype = 0 :=
    (Module.Free.chooseBasis ℤ (lattice R)).ext h
  exact LinearMap.congr_fun he z

theorem entry_ratio_basis (b d : X → F) (a : F) :
    (∀ z : Tests R, entry R b z = a * entry R d z) ↔
      ∀ i : TestIndex R, entry R b (integralTest R i) = a * entry R d (integralTest R i) := by
  have h := entry_basis R (fun x => 1 * b x - a * d x)
  simp_rw [entry_sub,one_mul,sub_eq_zero] at h
  exact h

end Lattice

section Components

variable {p : ℕ} [Fact p.Prime] {A : Type*} [AddCommGroup A] {ι : ZMod p →+ A}
variable {V : Type*} {J X : V → Type*}
variable [∀ v, AddCommGroup (X v)] [∀ v, Module (ZMod p) (X v)]
variable (L : ∀ v, J v → X v →ₗ[ZMod p] ZMod p)
variable (q r : Phase ι (∀ v, X v))
variable [DecidableEq V] [∀ v, Fintype (X v)]

abbrev LoopIndex (v : V) := TestIndex (pairs (readout (L v)))

def loopCoordinate (v : V) (i : LoopIndex L v) :=
  (innerPhase q v).coordinates (L v) (integralTest _ i)

omit [DecidableEq V] in
theorem loop_card (v : V) : Fintype.card (LoopIndex L v) ≤ Fintype.card (X v) ^ 2 := by
  simpa only [Fintype.card_prod,sq] using test_card (pairs (readout (L v)))

theorem finite_loop_ratio (v : V) (a : (ZMod p)ˣ) :
    (phaseData L q r).Ratio v v a ↔
      ∀ i, loopCoordinate L q v i = (a : ZMod p) * loopCoordinate L r v i := by
  have he := entry_ratio_basis (pairs (readout (L v)))
    (fun t => block q v v t.1 t.2) (fun t => block r v v t.1 t.2) (a : ZMod p)
  refine ⟨fun h i => h (.inl (⟨rfl⟩,integralTest _ i)),fun h t => ?_⟩
  rcases t with ⟨_,z⟩ | ⟨hne,_⟩
  · exact he.mpr h z
  exact (hne.down rfl).elim

theorem finite_loop_active (v : V) (a : (ZMod p)ˣ) :
    (phaseData L q r).Active v v a ↔
      (∀ i, loopCoordinate L q v i = (a : ZMod p) * loopCoordinate L r v i) ∧
      ∃ i, loopCoordinate L r v i ≠ 0 := by
  rw [Blocks.Active,finite_loop_ratio]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨⟨⟨_⟩,z⟩ | ⟨hne,_⟩,hz⟩
    · by_contra hn
      push Not at hn
      exact hz ((entry_basis (pairs (readout (L v)))
        (fun t => block r v v t.1 t.2)).mpr hn z)
    exact (hne.down rfl).elim
  rintro ⟨i,hi⟩
  exact ⟨.inl (⟨rfl⟩,integralTest _ i),hi⟩

end Components

end PhaseRigidity
