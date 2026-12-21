import PhaseDetection.Comparison
import PhaseDetection.TensorGrouping

/-!
# Tensor interpretation for the paired code

The two occurrences of a readout are indexed by Bool. Each labelled
party may use an arbitrary unitary matrix on its grouped local alphabet.
The common normalization cancels from equality of coordinate arrays.
-/

open Finset
open scoped Classical ComplexConjugate
namespace PhaseDetection.Tensor

open Refinement Glue

variable {F V J I : Type*} [Field F] [AddCommGroup V] [Module F V]

def doubled (L : J → V →ₗ[F] F) (j : J × Bool) : V → F :=
  L j.1

def permutation (π τ : J → Equiv.Perm I) (j : J × Bool) : Equiv.Perm I :=
  if j.2 then π j.1 else τ j.1

theorem matches_iff (L : J → V →ₗ[F] F) (π τ : J → Equiv.Perm I)
    (X Y : I → V) :
    words (doubled L) Y = wire (permutation π τ) (words (doubled L) X) ↔
      Match L π τ X Y := by
  constructor
  · intro h j i
    exact ⟨congrFun (congrFun h i) (j, true), congrFun (congrFun h i) (j, false)⟩
  · intro h
    funext i j
    rcases j with ⟨j, _ | _⟩
    · exact (h j i).2
    · exact (h j i).1

variable [Fintype F] [Fintype V] [Fintype J]

/-- Grouped local unitary conversion, written out on all basis coefficients. -/
def Grouped (D : Type*) [Fintype D] (L : J → V →ₗ[F] F)
    (ψ : AddChar F ℂ) (Q R : QuadraticForm F V) : Prop :=
  Converts (groupedRead D (doubled L)) (groupedWeight D (ψ ∘ Q))
    (groupedWeight D (ψ ∘ R))

variable [Fintype I]

theorem moment_tensor (L : J → V →ₗ[F] F) (Q : QuadraticForm F V)
    (π τ : J → Equiv.Perm I) (ψ : AddChar F ℂ) :
    moment L Q π τ ψ 1 =
    matchedSum (doubled L) (ψ ∘ Q) (permutation π τ) /
      (Fintype.card V : ℂ) ^ Fintype.card I := by
  rw [matchedSum_eq]
  unfold moment
  congr 1
  let valid := fun z : Tables I V => Match L π τ z.1 z.2
  let phase := fun z : Tables I V => ψ (defect Q z.1 z.2)
  calc
    _ = ∑ z : Tables I V with valid z, phase z := by
      rw [sum_subtype _ (p := valid) (F := inferInstance) (fun x => by simp)]
      simp only [one_mul, phase]
      exact Fintype.sum_equiv (Equiv.refl (Subtype valid)) _ _ (fun _ => rfl)
    _ = _ := by
      rw [sum_filter]
      refine sum_congr rfl fun z _ => ?_
      unfold term
      simp only [matches_iff, valid, phase, Function.comp_apply, defect, sub_eq_add_neg,
        AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj, Local.char_sum]

theorem Grouped.moment_pow_eq {D : Type*} [Fintype D] {L : J → V →ₗ[F] F}
    {ψ : AddChar F ℂ} {Q R : QuadraticForm F V}
    (h : Grouped D L ψ Q R) (π τ : J → Equiv.Perm I) :
    moment L Q π τ ψ 1 ^ Fintype.card D = moment L R π τ ψ 1 ^ Fintype.card D := by
  rw [moment_tensor, moment_tensor, div_pow, div_pow]
  exact congrArg (fun z : ℂ => z / ((Fintype.card V : ℂ) ^ Fintype.card I) ^ Fintype.card D)
    (power_eq_of_converts h (permutation π τ))

theorem Grouped.agree {p : ℕ} [Fact p.Prime] {W D : Type*}
    [AddCommGroup W] [Module (ZMod p) W] [Fintype W] [Fintype D]
    {L : J → W →ₗ[ZMod p] ZMod p}
    {ψ : AddChar (ZMod p) ℂ} {Q R : QuadraticForm (ZMod p) W}
    (h : Grouped D L ψ Q R) (n : ℕ) :
    Agree L ψ Q R n (· ^ Fintype.card D) :=
  fun _ _ π τ => h.moment_pow_eq π τ

end PhaseDetection.Tensor
