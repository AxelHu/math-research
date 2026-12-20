import ChainOptima.MaxFamily

/-! Isolation only needs finiteness of the positive superlevel sets
of the weights, and a fixed cardinality bound on a hereditary family. -/

noncomputable section
namespace ChainOptima

open scoped Classical

variable {α : Type*} {P : Set (Finset α)} {w : α → ℝ} {n : ℕ}

def FiniteUpper (w : α → ℝ) : Prop := ∀ b : ℝ, 0 < b → {x | b ≤ w x}.Finite

theorem Admissible.only_empty (h : Admissible P w n) (he : ∀ T ∈ P, T = ∅) :
    Isolated P w := by
  have hh : P = {∅} := by
    ext T
    exact ⟨he T,fun ht => show T ∈ P from (show T = ∅ from ht) ▸ h.empty⟩
  rw [hh]
  exact Isolated.singleton _ _

theorem FiniteUpper.meet (hw : FiniteUpper w) {b : ℝ} (hb : 0 < b) {n : ℕ} (hn : 0 < n) :
    ∃ F : Finset α, ∀ T : Finset α, T.card ≤ n → b < ∑ x ∈ T, w x → ∃ x ∈ F, x ∈ T := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  let H := hw _ (div_pos hb hp)
  refine ⟨H.toFinset,?_⟩
  intro T hT ht
  by_contra he
  have hh (x) (hx : x ∈ T) : w x ≤ b/n := by
    apply le_of_not_gt
    intro h
    exact he ⟨x,H.mem_toFinset.mpr h.le,hx⟩
  apply ht.not_ge
  calc
    ∑ x ∈ T, w x ≤ ∑ _x ∈ T, b/n := Finset.sum_le_sum hh
    _ = (T.card:ℝ)*(b/n) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ (n:ℝ)*(b/n) := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hT) (div_pos hb hp).le
    _ = b := mul_div_cancel₀ _ hp.ne'

theorem Admissible.isolated (h : Admissible P w n) (hw : FiniteUpper w) :
    Isolated P w := by
  induction n generalizing P with
  | zero =>
    exact h.only_empty fun T hT => Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (h.size T hT))
  | succ n ih =>
    by_cases hy : ∀ T ∈ P, T = ∅
    · exact h.only_empty hy
    push Not at hy
    obtain ⟨T,hT,hne⟩ := hy
    have hp := Finset.sum_pos (h.pos T hT) hne
    obtain ⟨F,hF⟩ := hw.meet (half_pos hp) (Nat.succ_pos n)
    have hh := h.meeting_isolated F fun x hx => (ih (h.remove hx)).require
    have hm (U) (hu : U ∈ P) (hb : (∑ x ∈ T, w x)/2 < ∑ x ∈ U, w x) : U ∈ meeting P F :=
      Or.inr ⟨hu,hF U (h.size U hu) hb⟩
    exact hh.extend (h.meeting_subset F) (hm T hT (half_lt_self hp)) (half_lt_self hp) hm

end ChainOptima
