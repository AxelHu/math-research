import PhaseDetection.GlueDigits
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Field.ZMod

/-!
# Binary scaling and change of readout

The extra rows preserve a specified scalar relation for every
zero-preserving relabeling that respects the row witnesses. The gain
of a change of column is inverted before choosing the binary multiplier.
Since later tests depend on the square of the gain, a representative
of either sign may be used.
-/

namespace PhaseDetection.Glue

/-- The leading digit is free. Two shared rows suffice for all remaining
digits, and they can be omitted when there are none. -/
def bitCost (e : ℕ) : ℕ := if e = 0 then 0 else 3 * e + 2

/-- Additional identity rows for joining two tests over the prime field. -/
def rows (p : ℕ) : ℕ := 1 + bitCost (Nat.log 2 ((p - 1) / 2))

/-- Comparison with two separate three-row additions per digit. -/
theorem rows_le (p : ℕ) : rows p ≤ 1 + 6 * Nat.log 2 ((p - 1) / 2) := by
  unfold rows bitCost
  split <;> omega

/-- The shared offsets cut the leading coefficient of the bound in half. -/
theorem rows_le_three (p : ℕ) : rows p ≤ 3 + 3 * Nat.log 2 ((p - 1) / 2) := by
  unfold rows bitCost
  split <;> omega

variable {F V J : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {L : J → V →ₗ[F] F} {j k : J}

/-- A binary multiplier, allowing the zero-digit case at no cost. -/
theorem AddColumn.binary (h : AddColumn L j) (e n : ℕ) (small : n < 2^(e+1)) :
    ∃ R : Finset V, R.card ≤ bitCost e ∧
      ∀ g, Respects L R g → g j (n : F) = (n : F) * g j 1 := by
  by_cases he : e = 0
  · subst e
    refine ⟨∅, Nat.zero_le _, fun g hg => ?_⟩
    have h01 : n = 0 ∨ n = 1 := by omega
    rcases h01 with rfl | rfl
    · simp [hg.1]
    · simp
  · rw [bitCost, if_neg he]
    exact h.digits e n small

/-- Uniform treatment of the same-column and different-column cases.
If the columns agree, even the single allocated row is unnecessary. -/
theorem Wiring.transfer (h : Wiring L) (j k : J) :
    ∃ r : F, r ≠ 0 ∧ ∀ a : F, ∃ x : V, ∀ g, Respects L {x} g →
      g k (r * a) = r * g j a := by
  by_cases he : j = k
  · subst k
    exact ⟨1, one_ne_zero, fun _ => ⟨0, fun _ _ => by simp⟩⟩
  · exact (h.2 j k he).transfer

section Prime

variable {p : ℕ} [Fact p.Prime]

/-- A signed representative with a predetermined absolute bound. -/
theorem short_scalar (hodd : Odd p) (x : ZMod p) :
    ∃ n : ℕ, n ≤ (p - 1) / 2 ∧ ((n : ZMod p) = x ∨ (n : ZMod p) = -x) := by
  by_cases small : x.val ≤ (p - 1) / 2
  · exact ⟨x.val, small, Or.inl (ZMod.natCast_zmod_val _)⟩
  refine ⟨(-x).val, ?_, Or.inr (ZMod.natCast_zmod_val _)⟩
  rw [ZMod.neg_val]
  obtain ⟨q, eq⟩ := hodd
  split <;> omega

/-- One finite set of rows enforces the desired squared ratio. In fact
the ratio itself is fixed up to a sign chosen before the relabeling. -/
theorem connect [Module (ZMod p) V] {L : J → V →ₗ[ZMod p] ZMod p}
    (hodd : Odd p) (h : Wiring L) (j k : J) (s : ZMod p) :
    ∃ (r : ZMod p) (R : Finset V), r^2 = s^2 ∧ R.card ≤ rows p ∧
      ∀ g, Respects L R g → g k r = r * g j 1 := by
  classical
  obtain ⟨u, hu, trans⟩ := h.transfer j k
  obtain ⟨n, hn, hsign⟩ := short_scalar hodd (s/u)
  have bound := hn.trans_lt (Nat.lt_pow_succ_log_self Nat.one_lt_two ((p - 1) / 2))
  obtain ⟨R, hR, mult⟩ := (h.1 j).binary _ n bound
  obtain ⟨x, transfer⟩ := trans n
  refine ⟨u * n, R ∪ {x}, ?_, ?_, ?_⟩
  · rcases hsign with pos | neg
    · rw [pos, mul_div_cancel₀ _ hu]
    · rw [neg, mul_neg, mul_div_cancel₀ _ hu, neg_sq]
  · have hc := Finset.card_union_le R {x}
    rw [Finset.card_singleton] at hc
    unfold rows
    omega
  · intro g hg
    rw [transfer g (hg.mono Finset.subset_union_right),
      mult g (hg.mono Finset.subset_union_left), mul_assoc]

end Prime

end PhaseDetection.Glue
