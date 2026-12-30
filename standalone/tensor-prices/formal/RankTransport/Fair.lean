module
public import RankTransport.Projection
public import SquareRepair.Mixture

/-!
# Binary lower coupling for a fully activated square minor
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical

open PhasePrices.SquareRepair

variable {I : Type*} [Fintype I] [DecidableEq I]

variable {K : Type*} [Field K]

def failed (a : I → K) (i : I) : Bool := if a i = 0 then false else true

def smaller (f : (I → Bool) → ℝ) :=
  ∀ a b, (∀ i, a i = true → b i = true) → f b ≤ f a

def fairAverage (f : (I → Bool) → ℝ) := (1/2 : ℝ) ^ Fintype.card I * ∑ x, f x

def offset (A : Matrix I I K) (d : I → K) (x : I → Bool) (i : I) :=
  d i + ∑ j, if x j then A i j else 0

def projected (p : I → K →+ K) (A : Matrix I I K) (d : I → K) (x : I → Bool) (i : I) :=
  if p i (offset A d x i) = 0 then false else true

omit [DecidableEq I] in
lemma projected_lower (p : I → K →+ K) (A : Matrix I I K) (d : I → K) (x : I → Bool) :
    ∀ i, projected p A d x i = true → failed (offset A d x) i = true := by
  intro i h
  by_cases hi : offset A d x i = 0
  · simp [projected,hi] at h
  simp [failed,hi]

omit [DecidableEq I] in
lemma projected_value (p : I → K →+ K) (hp : ∀ i, binaryMap (p i))
    (A : Matrix I I K) (d : I → K) (x : I → Bool) (i : I) :
    bits (K := K) (projected p A d x) i =
      p i (d i) + (Matrix.of (fun i j => p i (A i j))).mulVec (bits x) i := by
  have h : bits (K := K) (projected p A d x) i = p i (offset A d x i) := by
    rcases hp i (offset A d x i) with he|he <;> simp [bits,projected,he]
  rw [h,offset,map_add,map_sum]
  unfold Matrix.mulVec dotProduct
  congr 1
  refine sum_congr rfl fun j _ => ?_
  cases hx : x j <;> simp [bits,hx]

omit [DecidableEq I] in
lemma projected_injective (p : I → K →+ K) (hp : ∀ i, binaryMap (p i))
    (A : Matrix I I K)
    (he : Function.Injective (Matrix.of fun i j => p i (A i j)).mulVec)
    (d : I → K) : Function.Injective (projected p A d) := by
  intro x y hxy
  have h : bits (K := K) x = bits y := by
    apply he
    funext i
    have h := congrArg (fun z => bits (K := K) z i) hxy
    simp only [projected_value p hp,add_right_inj] at h
    exact h
  funext i
  exact bits_detect (congrFun h i)

theorem fair_test [Fintype K] [CharP K 2] (A : Matrix I I K)
    (ha : LinearIndependent K A.col) (d : I → K) (F : (I → Bool) → ℝ) (hF : smaller F) :
    (∑ x, F (failed (offset A d x))) ≤ ∑ x, F x := by
  obtain ⟨p,hp,he⟩ := extract_binary A ha
  let e := Equiv.ofBijective (projected p A d)
    (Finite.injective_iff_bijective.mp (projected_injective p hp A he d))
  exact (sum_le_sum fun x _ => hF _ _ (projected_lower p A d x)).trans_eq (Equiv.sum_comp e F)

end
end PhasePrices.RankTransport
