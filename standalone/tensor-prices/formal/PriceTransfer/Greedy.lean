module
public import PriceTransfer.Information

@[expose] public section

/-!
# Small determining sets in a finite additive code

Every additive code of size at most 2^k is distinguished by at most
k slots. We use only closure under subtraction. Each nontrivial
coordinate exposes at least one bit.
-/

namespace PhasePrices.Transfer

noncomputable section
open Finset

variable {I W : Type*} [DecidableEq I] [AddCommGroup W]

omit [DecidableEq I] in
private lemma halve (S : Finset (I → W))
    (hs : ∀ a ∈ S, ∀ b ∈ S, a - b ∈ S) (a : I → W) (ha : a ∈ S)
    (i : I) (hi : a i ≠ 0) [DecidableEq W] :
    2 * (S.filter (fun x => x i = 0)).card ≤ S.card := by
  let T := S.filter (fun x => x i = 0)
  let f : Bool × T → S := fun p =>
    if p.1 then ⟨a - p.2.val, hs a ha _ (mem_filter.mp p.2.property).1⟩
    else ⟨p.2.val, (mem_filter.mp p.2.property).1⟩
  have he (p : Bool × T) : (f p).val i = if p.1 then a i else 0 := by
    have hp := (mem_filter.mp p.2.property).2
    unfold f
    split <;> simp [hp]
  have hinj : Function.Injective f := by
    rintro ⟨b,x⟩ ⟨c,y⟩ h
    have eq := congrArg (fun p : S => p.val i) h
    rw [he, he] at eq
    cases b <;> cases c
    · exact Prod.ext rfl (Subtype.ext (congrArg (fun p : S => p.val) h))
    · exact False.elim (hi eq.symm)
    · exact False.elim (hi eq)
    · have h' : a - x.val = a - y.val := congrArg Subtype.val h
      exact Prod.ext rfl (Subtype.ext (sub_right_injective h'))
  simpa [T, Fintype.card_prod] using Fintype.card_le_of_injective f hinj

theorem small_information (k : ℕ) (S : Finset (I → W))
    (hs : ∀ a ∈ S, ∀ b ∈ S, a - b ∈ S) (hc : S.card ≤ 2 ^ k) :
    ∃ B : Finset I, B.card ≤ k ∧ Information S B := by
  classical
  induction k generalizing S with
  | zero =>
    refine ⟨∅, le_rfl, ?_⟩
    intro x hx y hy _
    exact card_le_one.mp hc x hx y hy
  | succ k ih =>
    by_cases he : ∃ a ∈ S, ∃ i, a i ≠ 0
    · obtain ⟨a, ha, i, hi⟩ := he
      let T := S.filter (fun x => x i = 0)
      have ht : ∀ a ∈ T, ∀ b ∈ T, a - b ∈ T := by
        intro u hu v hv
        obtain ⟨hu, hu0⟩ := mem_filter.mp hu
        obtain ⟨hv, hv0⟩ := mem_filter.mp hv
        exact mem_filter.mpr ⟨hs u hu v hv, by simp [hu0, hv0]⟩
      have hcard : T.card ≤ 2 ^ k := by
        have hh : 2 * T.card ≤ 2 ^ (k + 1) := (halve S hs a ha i hi).trans hc
        rw [pow_succ, mul_comm] at hh
        exact Nat.le_of_mul_le_mul_right hh (by decide)
      obtain ⟨B, hb, hp⟩ := ih T ht hcard
      refine ⟨insert i B, (card_insert_le _ _).trans (Nat.succ_le_succ hb), ?_⟩
      intro x hx y hy eq
      have hm : x - y ∈ T := mem_filter.mpr
        ⟨hs x hx y hy, sub_eq_zero.mpr (eq i (mem_insert_self ..))⟩
      have hz : (0 : I → W) ∈ T := by simpa using ht _ hm _ hm
      exact sub_eq_zero.mp (hp _ hm _ hz fun j hj =>
        sub_eq_zero.mpr (eq j (mem_insert_of_mem hj)))
    · push Not at he
      exact ⟨∅, Nat.zero_le _, fun x hx y hy _ => funext fun i =>
        (he x hx i).trans (he y hy i).symm⟩

end
end PhasePrices.Transfer
