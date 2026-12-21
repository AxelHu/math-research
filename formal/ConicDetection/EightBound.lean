import ConicDetection.HarmonicOrders

/-!
# An upper bound with the sharp leading constant

For a field of order q let T = (q+1)q(q-1). Each marked harmonic
partition contributes at least 128 orders. Each other layout has at
most T q² marked orders. Hence the number of effective eight-sets
is at most T(q³ + 384q²)/128, with leading term q⁶/128.
-/

namespace ConicDetection.Four

open HarmonicOrders Finset

variable {F : Type*} [Field F] [DecidableEq F]

private abbrev Other (F : Type*) [Field F] [DecidableEq F] :=
  Marked .I F ⊕ Marked .J F ⊕ Marked .K F

private abbrev Weighted (F : Type*) [Field F] [DecidableEq F] :=
  Marked .H F ⊕ (Other F × Choice)

private noncomputable def encode (m : Marks F) (u : Choice) : Weighted F :=
  match m with
  | .inl p => .inl (arrange p u)
  | .inr t => .inr (t,u)

private def forget : Weighted F → Finset (Option F)
  | .inl p => underlying (.inl p)
  | .inr (t,_) => underlying (.inr t)

private theorem recover_set (m : Marks F) (u : Choice) :
    forget (encode m u) = underlying m := by
  cases m with
  | inl p => exact arrange_image p u
  | inr => rfl

private theorem recover_choice (m : Marks F) : Function.Injective (encode m) := by
  cases m with
  | inl p => exact fun _ _ h => arrange_injective p (Sum.inl.inj h)
  | inr t => exact fun _ _ h => (Prod.mk.inj (Sum.inr.inj h)).2

variable [Fintype F]

/-- Counting unordered sets of eight distinct sites. Only the finite
permutation classification is assumed in addition to the field data. -/
theorem weighted_eight_set_bound (hF : ringChar F ≠ 2)
    {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    Nat.card (DetectedSets ψ) * 128 ≤ (Fintype.card F + 1).descFactorial 3 *
      (Fintype.card F^3 + 384 * Fintype.card F^2) := by
  choose f hf using mark_exists hF hψ
  let g : DetectedSets ψ × Choice → Weighted F := fun z => encode (f z.1) z.2
  have hi : Function.Injective g := by
    rintro ⟨s,u⟩ ⟨t,v⟩ he
    change encode (f s) u = encode (f t) v at he
    have hs : s = t := by
      have h := congrArg forget he
      rw [recover_set, recover_set, hf s, hf t] at h
      exact Subtype.ext h
    subst t
    exact Prod.ext rfl (recover_choice _ he)
  have h := Nat.card_le_card_of_injective g hi
  rw [Nat.card_prod, choices] at h
  refine h.trans ?_
  rw [Weighted, Nat.card_sum, Nat.card_prod, choices, Other, Nat.card_sum, Nat.card_sum]
  simp only [marked_card]
  obtain ⟨hh,hi',hj,hk⟩ := locus_bounds F
  apply le_trans (Nat.add_le_add (Nat.mul_le_mul_left _ hh)
    (Nat.mul_le_mul_right 128 (Nat.add_le_add (Nat.mul_le_mul_left _ hi')
      (Nat.add_le_add (Nat.mul_le_mul_left _ hj) (Nat.mul_le_mul_left _ hk)))))
  exact le_of_eq (by ring)

end ConicDetection.Four
