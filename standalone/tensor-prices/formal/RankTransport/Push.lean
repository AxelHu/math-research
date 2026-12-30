module
public import RankTransport.Forest
public import SquareRepair.Slots

/-!
# Passing from independent letters to independent projections

The observation maps are arbitrary. Multiple letters may give the same
observation. The only separation hypothesis concerns the chosen changes.
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical


open PhasePrices.SquareRepair

variable {J V E : Type*} [Fintype J] [DecidableEq J]
    {Y : J → Type*} [∀ j, Fintype (Y j)] [Fintype V]

def pushMass {D : Type*} [Fintype D] (p : D → ℝ) (f : D → V) (v : V) :=
  ∑ y, if f y = v then p y else 0

omit [Fintype V] in
lemma push_nn {D : Type*} [Fintype D] (p : D → ℝ) (f : D → V)
    (hp : ∀ y, 0 ≤ p y) (v : V) : 0 ≤ pushMass p f v := by
  exact sum_nonneg fun y _ => by split; exact hp y; exact le_rfl

lemma push_total {D : Type*} [Fintype D] (p : D → ℝ) (f : D → V)
    (hp : ∑ y, p y = 1) : ∑ x, pushMass p f x = 1 := by
  unfold pushMass
  rw [sum_comm]
  simpa using hp

omit [Fintype V] in
lemma atom_le_push {D : Type*} [Fintype D] (p : D → ℝ) (f : D → V)
    (hp : ∀ y, 0 ≤ p y) (a : D) : p a ≤ pushMass p f (f a) := by
  have h := single_le_sum (f := fun y => if f y = f a then p y else 0)
    (fun y _ => by split; exact hp y; exact le_rfl) (mem_univ a)
  simpa [pushMass] using h

lemma push_product (P : (j : J) → Y j → ℝ) (f : (j : J) → Y j → V)
    (F : (J → V) → ℝ) :
    (∑ y, massAt P y * F (fun j => f j (y j))) =
      ∑ z : J → V, (∏ j, pushMass (P j) (f j) (z j)) * F z := by
  simp only [pushMass, Fintype.prod_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  have he (z : J → V) : (∀ j ∈ univ, f j (y j) = z j) ↔ (fun j => f j (y j)) = z :=
    ⟨fun h => funext fun j => h j (mem_univ _), fun h j _ => congrFun h j⟩
  simp only [prod_ite_zero, he, ite_mul, zero_mul, Fintype.sum_ite_eq]
  rfl

variable {K : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype E]

theorem independent_atoms (P : (j : J) → Y j → ℝ)
    (f : (j : J) → Y j → V) (slot : E → J)
    (u v : (e : E) → Y (slot e)) (w : E → ℝ)
    (hp : ∀ j y, 0 ≤ P j y) (hP : ∀ j, ∑ y, P j y = 1)
    (hw : ∀ e, 0 ≤ w e)
    (hu : ∀ e, w e ≤ P (slot e) (u e)) (hv : ∀ e, w e ≤ P (slot e) (v e))
    (hi : LinearIndependent K (fun e => f (slot e) (v e) - f (slot e) (u e))) (z : V) :
    (∑ y : (j : J) → Y j, if (∑ j, f j (y j)) = z then massAt P y else 0) ≤
      ∏ e, (1 - w e) := by
  have he := push_product P f (fun a => if (∑ j, a j) = z then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at he
  rw [he]
  exact concentration (fun j => pushMass (P j) (f j))
    (fun e => f (slot e) (u e)) (fun e => f (slot e) (v e)) slot w
    (fun _ => push_nn _ _ (hp _)) (fun _ => push_total _ _ (hP _)) hw
    (fun e => (hu e).trans (atom_le_push _ _ (hp _) _))
    (fun e => (hv e).trans (atom_le_push _ _ (hp _) _)) hi z

end
end PhasePrices.RankTransport
