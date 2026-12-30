module
public import RankTransport.Modes

/-!
# Anticoncentration from independent two-point changes
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical


variable {K V E J : Type*} [Field K] [AddCommGroup V] [Module K V]

lemma product_tail (w : E → ℝ) (h : ∀ e, 0 ≤ w e) (hu : ∀ e, w e ≤ 1)
    (A : Finset E) :
    1 - (∑ e ∈ A, w e) ≤ ∏ e ∈ A, (1 - w e) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | @insert i A hi ih =>
    rw [sum_insert hi, prod_insert hi]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (hu i)))
    have hs : 0 ≤ ∑ e ∈ A, w e := sum_nonneg fun e _ => h e
    linarith [mul_nonneg (h i) hs]

variable [Fintype V] [Fintype E] [Fintype J] [DecidableEq J]

omit [Fintype J] in
lemma fibre_mass (P : J → V → ℝ) (u v : E → V)
    (slot : E → J) (w : E → ℝ)
    (hp : ∀ j x, 0 ≤ P j x) (hP : ∀ j, ∑ x, P j x = 1)
    (hu : ∀ e, w e ≤ P (slot e) (u e)) (hv : ∀ e, w e ≤ P (slot e) (v e))
    (hi : LinearIndependent K (fun e => v e - u e)) (j : J)
    (m : V → V) (hm : ∀ x y, y - x ∈ piece K (fun e => v e - u e) slot j → m x = m y) :
    (∑ x, if x = m x then P j x else 0) ≤ 1 - ∑ e : {e // slot e = j}, w e.val := by
  refine fixed_mass (K := K) (fun e : {e // slot e = j} => u e.val) (fun e => v e.val)
    m (hi.comp _ Subtype.val_injective) ?_ (P j) _ (hp j) (hP j) ?_ ?_
  · intro e
    exact hm _ _ (subset_span ⟨e.val,e.property,rfl⟩)
  · intro e; simpa [e.property] using hu e.val
  · intro e; simpa [e.property] using hv e.val

/-- Each summand may supply many edges. We first keep the stronger bound
with one subtraction for the whole fibre of each summand. -/
theorem concentration_grouped (P : J → V → ℝ) (u v : E → V)
    (slot : E → J) (w : E → ℝ)
    (hp : ∀ j x, 0 ≤ P j x) (hP : ∀ j, ∑ x, P j x = 1)
    (hu : ∀ e, w e ≤ P (slot e) (u e)) (hv : ∀ e, w e ≤ P (slot e) (v e))
    (hi : LinearIndependent K (fun e => v e - u e)) (z : V) :
    (∑ x : J → V, if (∑ j, x j) = z then ∏ j, P j (x j) else 0) ≤
      ∏ j, (1 - ∑ e : {e // slot e = j}, w e.val) := by
  let d : E → V := fun e => v e - u e
  choose m hm using fun j => choose_modes (piece K d slot j) (P j)
  have hinj := encode_success d hi slot m (fun j => (hm j).2.1) z
  refine (bound_by_modes P hp m (fun j => (hm j).1)
    (fun j => (hm j).2.2.2) z hinj).trans ?_
  apply prod_le_prod₀
  · intro j _
    exact sum_nonneg fun x _ => by split; exact hp j x; exact le_rfl
  exact fun j _ => fibre_mass P u v slot w hp hP hu hv hi j (m j) (hm j).2.2.1

/-- All edge charges multiply, even with repeated slots. -/
theorem concentration (P : J → V → ℝ) (u v : E → V)
    (slot : E → J) (w : E → ℝ)
    (hp : ∀ j x, 0 ≤ P j x) (hP : ∀ j, ∑ x, P j x = 1)
    (hw : ∀ e, 0 ≤ w e)
    (hu : ∀ e, w e ≤ P (slot e) (u e)) (hv : ∀ e, w e ≤ P (slot e) (v e))
    (hi : LinearIndependent K (fun e => v e - u e)) (z : V) :
    (∑ x : J → V, if (∑ j, x j) = z then ∏ j, P j (x j) else 0) ≤ ∏ e, (1 - w e) := by
  have hw1 (e : E) : w e ≤ 1 := (hu e).trans ((single_le_sum
    (f := P (slot e)) (fun _ _ => hp _ _) (mem_univ _)).trans_eq (hP _))
  have h0 (j : J) : 0 ≤ 1 - ∑ e : {e // slot e = j}, w e.val := by
    obtain ⟨m,hm⟩ := choose_modes (piece K (fun e => v e - u e) slot j) (P j)
    have hM := fibre_mass P u v slot w hp hP hu hv hi j m hm.2.2.1
    exact (sum_nonneg (fun x _ => by split; exact hp j x; exact le_rfl)).trans hM
  refine (concentration_grouped P u v slot w hp hP hu hv hi z).trans ?_
  rw [← Fintype.prod_fiberwise slot (fun e => 1 - w e)]
  exact prod_le_prod₀ (fun j _ => h0 j) (fun j _ =>
    product_tail (fun e : {e // slot e = j} => w e.val) (fun _ => hw _) (fun _ => hw1 _) _)

end
end PhasePrices.RankTransport
