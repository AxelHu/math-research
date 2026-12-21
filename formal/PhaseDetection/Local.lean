import PhaseDetection.LocalBalanced
import Mathlib.Algebra.Field.ZMod
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# The balanced-table kernel consists exactly of local phases

No polynomial condition is placed on the one-variable summands.
The implication from kernel membership uses divisibility. The reverse
implication uses only injectivity of the additive character.
-/

namespace PhaseDetection.Local

open Glue Refinement

variable {F V J A : Type*} [Field F] [AddCommGroup V] [Module F V]
variable [Fintype J] [AddCommGroup A]

/-- Factorization into an arbitrary single-variable contribution per column. -/
def Factors (L : J → V →ₗ[F] F) (f : V → A) : Prop :=
  ∃ h : J → F → A, ∀ x, f x = ∑ j, h j (L j x)

/-- Integer coordinate of one readout value in one column. -/
def pulse [DecidableEq J] [DecidableEq F] (j : J) (a : F) : J × F → ℤ :=
  fun t => if t.1 = j then (if a = t.2 then 1 else 0) else 0

theorem incidence_eq [DecidableEq J] [DecidableEq F] (L : J → V →ₗ[F] F) (x : V) :
    incidence L x = ∑ j, pulse j (L j x) := by
  funext t
  rw [Finset.sum_apply, Finset.sum_eq_single t.1]
  · simp [incidence, pulse]
  · intro j _ hne
    simp [pulse, Ne.symm hne]
  · simp

/-- Cancellation in each column needs no divisibility. -/
theorem Factors.invisible {L : J → V →ₗ[F] F} {Q : QuadraticForm F V}
    {ι : F →+ A} (h : Factors L (ι ∘ Q)) (hi : Function.Injective ι) :
    Invisible L Q := by
  obtain ⟨g, hg⟩ := h
  intro _ k _ π X Y hm
  rw [defect, sub_eq_zero]
  apply hi
  rw [map_sum, map_sum]
  change (∑ i, (ι ∘ Q) (X i)) = ∑ i, (ι ∘ Q) (Y i)
  simp_rw [hg]
  rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ (α := Fin k))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp (π j) (fun i => g j (L j (X i)))]
  exact Finset.sum_congr rfl fun i _ => congrArg (g j) (hm j i).1.symm

variable [Fintype V] [Nonempty J]

/-- Divisibility permits a simultaneous extension to all lattice coordinates.
This direction does not require the character to be injective. -/
theorem factors_of_invisible [DivisibleBy A ℤ] {L : J → V →ₗ[F] F}
    {Q : QuadraticForm F V} (h : Invisible L Q) (ι : F →+ A) :
    Factors L (ι ∘ Q) := by
  classical
  obtain ⟨g, hg⟩ := factor (incidence L) (ι ∘ Q) (kills_relations h ι)
  refine ⟨fun j a => g (pulse j a), fun x => ?_⟩
  rw [hg x, incidence_eq, map_sum]

/-- General additive phases. The ground field need not be finite. -/
theorem invisible_iff_factors [DivisibleBy A ℤ] (L : J → V →ₗ[F] F)
    (Q : QuadraticForm F V) (ι : F →+ A) (hi : Function.Injective ι) :
    Invisible L Q ↔ Factors L (ι ∘ Q) :=
  ⟨fun h => factors_of_invisible h ι, fun h => h.invisible hi⟩

/-- The canonical additive character into the full group of angles modulo one. -/
theorem invisible_iff_addCircle {p : ℕ} [Fact p.Prime] [Module (ZMod p) V]
    (L : J → V →ₗ[ZMod p] ZMod p) (Q : QuadraticForm (ZMod p) V) :
    Invisible L Q ↔ Factors L (ZMod.toAddCircle ∘ Q) :=
  invisible_iff_factors L Q ZMod.toAddCircle (ZMod.toAddCircle_injective p)

end PhaseDetection.Local
