module

public import OrderedPhases.Incidence
public import Mathlib.GroupTheory.FreeGroup.Basic

@[expose] public section

/-!
# Alternating words and integer row counts

A word is a list of ordered pairs. Each pair contributes a positive
row followed by a negative row. Depth is measured in pairs, so the
total number of rows is twice the depth.
-/

namespace OrderedPhases

variable {X J D A G : Type*} [AddCommGroup A] [Group G]

abbrev Word (X : Type*) := List (X × X)

def readWord (u : X → G) (w : Word X) : G := (w.map fun a => u a.1 * (u a.2)⁻¹).prod

def signed (q : X → A) (w : Word X) : A := (w.map fun a => q a.1 - q a.2).sum

/-- The zero symbol, if present, is an ordinary generator. -/
def Cancels (L : J → X → D) (w : Word X) : Prop :=
  ∀ j, readWord (fun x => FreeGroup.of (L j x)) w = 1

theorem readWord_append (u : X → G) (v w : Word X) :
    readWord u (v ++ w) = readWord u v * readWord u w := by simp [readWord]

theorem signed_append (q : X → A) (v w : Word X) :
    signed q (v ++ w) = signed q v + signed q w := by simp [signed]

theorem map_readWord {H : Type*} [Group H] (φ : G →* H) (u : X → G) (w : Word X) :
    φ (readWord u w) = readWord (fun x => φ (u x)) w := by
  simp [readWord,map_list_prod,List.map_map,Function.comp_def]

theorem signed_additive (q : X → A) (w : Word X) :
    readWord (fun x => Multiplicative.ofAdd (q x)) w = Multiplicative.ofAdd (signed q w) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    simp only [readWord,List.map_cons,List.prod_cons] at ih ⊢
    rw [ih]
    change Multiplicative.ofAdd (q a.1 + -q a.2 + signed q w) = _
    simp [signed,sub_eq_add_neg]

/-- Evaluate a trivial free word in any target group. -/
theorem Cancels.read {L : J → X → D} {w : Word X} (h : Cancels L w)
    (j : J) (u : D → G) : readWord (fun x => u (L j x)) w = 1 := by
  have hh := congrArg (FreeGroup.lift u) (h j)
  simpa only [map_readWord,FreeGroup.lift_apply_of,map_one] using hh

theorem Cancels.zero {L : J → X → D} {w : Word X} (h : Cancels L w)
    (j : J) (q : D → A) : signed (fun x => q (L j x)) w = 0 := by
  have hh := h.read j (fun s => Multiplicative.ofAdd (q s))
  rw [signed_additive] at hh
  exact Multiplicative.ofAdd.injective hh

def opposite (w : Word X) : Word X := w.reverse.map Prod.swap

theorem opposite_cons (a : X × X) (w : Word X) :
    opposite (a :: w) = opposite w ++ [a.swap] := by simp [opposite]

theorem readWord_opposite (u : X → G) (w : Word X) :
    readWord u (opposite w) = (readWord u w)⁻¹ := by
  induction w with
  | nil => simp [opposite,readWord]
  | cons a w ih =>
    rw [opposite_cons,readWord_append,ih]
    simp [readWord]

theorem signed_opposite (q : X → A) (w : Word X) :
    signed q (opposite w) = -signed q w := by
  induction w with
  | nil => simp [opposite,signed]
  | cons a w ih =>
    rw [opposite_cons,signed_append,ih]
    simp [signed,neg_add_rev]

variable [DecidableEq X]

def count (w : Word X) : X → ℤ := signed (fun x => Pi.single x 1) w

theorem count_append (v w : Word X) : count (v ++ w) = count v + count w :=
  signed_append _ _ _

theorem count_opposite (w : Word X) : count (opposite w) = -count w :=
  signed_opposite _ _

variable [Fintype X]

theorem eval_count (q : X → A) (w : Word X) : eval q (count w) = signed q w := by
  induction w with
  | nil => exact map_zero _
  | cons a w ih =>
    change eval q ((Pi.single a.1 1 - Pi.single a.2 1) + count w) = _
    rw [map_add,map_sub,eval_single,eval_single,ih]
    simp [signed]

theorem count_total (w : Word X) : ∑ x, count w x = 0 := by
  simpa [eval_apply,signed] using eval_count (fun _ => (1 : ℤ)) w

theorem Cancels.balanced [DecidableEq D] {L : J → X → D} {w : Word X}
    (h : Cancels L w) : count w ∈ relations L := by
  change eval (incidence L) (count w) = 0
  funext j
  have hh := h.zero j (fun s => (Pi.single s 1 : D → ℤ))
  rw [← eval_count] at hh
  simpa only [eval_apply,incidence,Finset.sum_apply,Pi.smul_apply,Pi.zero_apply] using hh

end OrderedPhases
