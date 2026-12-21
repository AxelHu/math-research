import IrregularPins.RankTests

/-! A strict downward jump pays one unit. The signed sum only loses the two ends. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins.Persist


theorem integer_jump {a b d : ℕ} (hb : b ≤ d) {P Q : Prop}
    (h : ¬ P → ¬ Q → b ≤ a) :
    mark (a ≠ b) ≤ (d+1:ℝ)*(mark P+mark Q) + ((a:ℝ)-b) := by
  by_cases he : P ∨ Q
  · have ht : 1 ≤ mark P+mark Q := by
      rcases he with hp|hq
      · exact le_add_of_le_of_nonneg (by rw [mark,if_pos hp]) (mark_nonneg _)
      · exact le_add_of_nonneg_of_le (mark_nonneg _) (by rw [mark,if_pos hq])
    have hw := mul_le_mul_of_nonneg_left ht (show 0 ≤ (d:ℝ)+1 by positivity)
    linarith only [hw,mark_le_one (a ≠ b),Nat.cast_le (α:=ℝ) |>.mpr hb, Nat.cast_nonneg (α:=ℝ) a]
  obtain ⟨hp,hq⟩ := not_or.mp he
  unfold mark
  rw [if_neg hp,if_neg hq,add_zero,mul_zero,zero_add]
  have := h hp hq
  split
  · rw [le_sub_iff_add_le]
    exact_mod_cast (show 1+b ≤ a by omega)
  · exact sub_nonneg.mpr (by exact_mod_cast this)

variable {Ω I V : Type*} [Fintype Ω] {d J : ℕ}
  (A : Tubes Ω V d) (Q : Law Ω) (f : ℕ → Ω → I) (i : ℕ) (lost : ℕ → Ω → Prop)

def changed (j : ℕ) (x : Ω) := rank A Q f i j x ≠ rank A Q f i (A.step i+j) x

theorem drift (hn : Nested f (J+A.step i)) :
    Q.tally J (changed A Q f i) ≤
      (d+1:ℝ)*(Q.tally J (unequal A Q f i) + Q.tally J (childFail A Q f i lost)) +
        A.step i * (d:ℝ) := by
  have hp (x : Ω) (hx : 0 < Q.w x) (j) (hj : j ∈ range J) :
      mark (changed A Q f i j x) ≤
        (d+1:ℝ)*(mark (unequal A Q f i j x) + mark (childFail A Q f i lost j x)) +
        ((rank A Q f i j x:ℝ)-rank A Q f i (A.step i+j) x) := by
    apply integer_jump (rank_le A Q f i _ x)
    intro h₁ h₂
    have hs := mem_range.mp hj
    have hr : Refines (f j) (f (A.step i+j)) := hn _ _ (by omega) (by omega)
    have hm := child_test A Q f i j hx hr (retained A Q f i lost j)
      (fun _ hy => hy.1) (lt_of_not_ge h₂)
    exact hm.trans (not_ne_iff.mp h₁).ge
  rw [Law.tally_eq, Law.tally_eq, Law.tally_eq,←Law.ev_add,←Law.ev_scale,
    ←Q.ev_const (A.step i * (d:ℝ)),←Law.ev_add]
  apply Q.ev_mono
  intro x hx
  have ht := sum_le_sum (hp x hx)
  rw [sum_add_distrib,←mul_sum,sum_add_distrib] at ht
  apply ht.trans
  apply add_le_add le_rfl
  have h₁ (j : ℕ) : (rank A Q f i j x:ℝ) ≤ d := by exact_mod_cast rank_le A Q f i j x
  have hh := window (fun j => (d:ℝ)-rank A Q f i j x) J (A.step i)
    (fun j => sub_nonneg.mpr (h₁ j)) (fun _ => sub_le_self _ (Nat.cast_nonneg _))
  simpa only [sub_sub_sub_cancel_left] using hh

end IrregularPins.Persist
