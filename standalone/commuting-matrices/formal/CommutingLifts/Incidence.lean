module
public import CommutingLifts.Edge
public import CommutingLifts.Tangent

/-!
# Commutation on an edge-indexed family
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

open Matrix Tensor

namespace Network

variable {E V I K : Type*} [Field K] [Fintype I]

/-- Edges are indexed once. No order on the index or endpoint set is required. -/
def Cuts (s t : E → V) : Prop :=
  ∀ i, ∃ S : Set V, s i ∈ S ∧ t i ∉ S ∧ ∀ j, j ≠ i → (s j ∈ S ↔ t j ∈ S)

def Compatible {R : Type*} [CommRing R] (s t : E → V) (A : V → Matrix I I R) : Prop :=
  ∀ i, Commute (A (s i)) (A (t i))

def derivative (s t : E → V) (A : V → Matrix I I K) :
    (V → Matrix I I K) →ₗ[K] (E → Matrix I I K) where
  toFun Y e := delta (A (s e)) (A (t e)) (Y (s e)) (Y (t e))
  map_add' _ _ := funext fun _ => delta_add _ _ _ _ _ _
  map_smul' _ _ := funext fun _ => delta_smul _ _ _ _ _

variable [Fintype E] [DecidableEq V]

def push {M : Type*} [AddCommMonoid M] (s : E → V) (X : E → M) (v : V) : M :=
  ∑ i, if s i = v then X i else 0

def incident (t : E → V) (A : V → Matrix I I K) (Z : E → Matrix I I K) (i : E) :=
  bracket (A (t i)) (Z i)

def balance (s t : E → V) (A : V → Matrix I I K) (Z : E → Matrix I I K) (v : V) :=
  push s (incident t A Z) v + push t (incident s A Z) v

variable [Fintype V]

theorem sum_push {M : Type*} [AddCommMonoid M] (s : E → V) (X : E → M) :
    ∑ v, push s X v = ∑ i, X i := by
  unfold push
  rw [Finset.sum_comm]
  simp

lemma trace_push (s : E → V) (X : E → Matrix I I K) (Y : V → Matrix I I K) :
    ∑ v, trace (Y v * push s X v) = ∑ i, trace (Y (s i) * X i) := by
  rw [← sum_push s (fun i => trace (Y (s i) * X i))]
  refine Finset.sum_congr rfl fun v _ => ?_
  simp only [push,Matrix.mul_sum,trace_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · subst v
    rfl
  · simp

/-- The adjoint of the commutation derivative is the balance equation. -/
theorem adjoint (s t : E → V) (A Y : V → Matrix I I K) (Z : E → Matrix I I K) :
    ∑ i, trace (derivative s t A Y i * Z i) =
      ∑ v, trace (Y v * balance s t A Z v) := by
  simp only [balance,Matrix.mul_add,trace_add,Finset.sum_add_distrib,trace_push]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change trace (delta _ _ _ _ * Z i) = _
  rw [trace_delta,add_comm (Z i * A (s i))]
  rfl

end Network

end
end CommutingLifts
