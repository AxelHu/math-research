module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
# A sparse inverse for the responses of shared labels

A probe indexed by B returns zero on the labels supported in B and one
on all other labels. Only supports of size at least two are needed.
Their inverse is the negative Boolean Möbius matrix with three rows
removed whenever possible. The empty set and one singleton have equal
responses but opposite coefficients. The full set has zero response.
-/

noncomputable section

namespace NormWires

open Finset

variable {I : Type*} [DecidableEq I]

/-- The response of the probe indexed by B to a unit label on T. -/
def response (B T : Finset I) : ℝ := if T ⊆ B then 0 else 1

def sign (S B : Finset I) : ℝ := (-1 : ℝ) ^ (S.card - B.card)

omit [DecidableEq I] in
theorem abs_sign (S B : Finset I) : |sign S B| = 1 := by
  rw [sign,abs_pow,abs_neg,abs_one,one_pow]

/-- Pair sets differing only at a single point a. -/
theorem cancel_at (S : Finset I) {a : I} (ha : a ∈ S) (g : Finset I → ℝ)
    (hg : ∀ B, g (insert a B) = g B) :
    (∑ B ∈ S.powerset, sign S B * g B) = 0 := by
  conv_lhs =>
    arg 1
    rw [← insert_erase ha]
  rw [sum_powerset_insert (notMem_erase a S),← sum_add_distrib]
  refine sum_eq_zero fun B hB => ?_
  have hsub := mem_powerset.mp hB
  have hn : a ∉ B := fun ha' => notMem_erase a S (hsub ha')
  have hlt := (card_le_card hsub).trans_lt (card_erase_lt_of_mem ha)
  have he : S.card - B.card = S.card - (B.card + 1) + 1 := by omega
  rw [hg B,sign,sign,card_insert_of_notMem hn,he,pow_succ]
  ring

theorem sum_supported (S T : Finset I) :
    (∑ B ∈ S.powerset, sign S B * (if T ⊆ B then 1 else 0)) =
      if S = T then 1 else 0 := by
  by_cases hs : S = T
  · subst T
    rw [sum_eq_single_of_mem S (mem_powerset.mpr (Subset.rfl : S ⊆ S))]
    · simp [sign]
    intro B hB hn
    have hf : ¬ S ⊆ B := fun hb => hn (Subset.antisymm (mem_powerset.mp hB) hb)
    simp [hf]
  rw [ite_eq_right hs]
  by_cases ht : S ⊆ T
  · refine sum_eq_zero fun B hB => ?_
    have hf : ¬ T ⊆ B := fun hb => hs (Subset.antisymm ht (hb.trans (mem_powerset.mp hB)))
    simp [hf]
  obtain ⟨a,ha,hna⟩ := not_subset.mp ht
  apply cancel_at S ha
  intro B
  simp only [subset_insert_iff_of_notMem hna]

theorem full_inverse (S T : Finset I) (hs : S.Nonempty) :
    -(∑ B ∈ S.powerset, sign S B * response B T) =
      if S = T then 1 else 0 := by
  obtain ⟨a,ha⟩ := hs
  have he (B : Finset I) :
      response B T = 1 - (if T ⊆ B then 1 else 0) := by
    unfold response
    split <;> simp
  simp only [he,mul_sub,sum_sub_distrib]
  have hz := cancel_at S ha (fun _ => 1) (fun _ => rfl)
  rw [hz,sum_supported,zero_sub,neg_neg]

/-- A chosen singleton inside each nonempty support. -/
def pivot (S : Finset I) : Finset I :=
  if h : S.Nonempty then {h.choose} else ∅

omit [DecidableEq I] in
theorem pivot_card {S : Finset I} (hs : S.Nonempty) : (pivot S).card = 1 := by
  rw [pivot,dite_eq_left hs,card_singleton]

theorem pivot_mem {S : Finset I} (hs : S.Nonempty) : pivot S ∈ S.powerset.erase ∅ := by
  rw [mem_erase,pivot,dite_eq_left hs,mem_powerset,singleton_subset_iff]
  exact ⟨(singleton_nonempty _).ne_empty,hs.choose_spec⟩

variable [Fintype I]

/-- The probes actually used by a row of the inverse. -/
def probes (S : Finset I) : Finset (Finset I) :=
  ((S.powerset.erase ∅).erase (pivot S)).erase univ

theorem inverse (S T : Finset I) (hs : S.Nonempty) (ht : 2 ≤ T.card) :
    -(∑ B ∈ probes S, sign S B * response B T) =
      if S = T then 1 else 0 := by
  let g := fun B => sign S B * response B T
  have hz : g univ = 0 := by simp [g,response]
  have hpair : g ∅ + g (pivot S) = 0 := by
    have hp := pivot_card hs
    have he : ¬ T ⊆ ∅ := fun h => by
      have hh := card_le_card h
      rw [card_empty] at hh
      omega
    have hn : ¬ T ⊆ pivot S := fun h => by
      have hh := card_le_card h
      omega
    have hcard := card_pos.mpr hs
    have hs' : S.card = S.card - 1 + 1 := by omega
    simp only [g,response,ite_eq_right he,ite_eq_right hn,mul_one,sign,card_empty,
      Nat.sub_zero,hp]
    conv_lhs =>
      lhs
      rw [hs',pow_succ]
    ring
  have hsum (A : Finset (Finset I)) : ∑ B ∈ A.erase univ, g B = ∑ B ∈ A, g B := by
    by_cases h : univ ∈ A
    · rw [sum_erase_eq_sub h,hz,sub_zero]
    rw [erase_eq_of_notMem h]
  change -(∑ B ∈ probes S, g B) = _
  rw [probes,hsum,sum_erase_eq_sub (pivot_mem hs),
    sum_erase_eq_sub (mem_powerset.mpr (empty_subset S)),sub_sub,hpair,sub_zero]
  exact full_inverse S T hs

end NormWires
