module

public import OrderedGluing.Budget

@[expose] public section

/-!
# Four letters and two gluings

A rectangle is available whenever each player identifies the two
parallel edges in at least one direction. The chosen direction may
depend on the player. No group operation on the support is necessary.
-/

noncomputable section

namespace OrderedPhases.Power

variable {X J D I : Type} (L : J → X → D)

def Rectangle (a b c d : X) : Prop :=
  ∀ j, (L j a = L j b ∧ L j c = L j d) ∨ (L j a = L j d ∧ L j c = L j b)

theorem Rectangle.cancels {a b c d : X} (h : Rectangle L a b c d) :
    Cancels L [(a,b),(c,d)] := by
  intro j
  rcases h j with ⟨ha, hc⟩ | ⟨ha, hc⟩
  · simp [readWord, ha, hc]
  simp [readWord, ha, hc, mul_assoc]

theorem parallelogram [AddCommGroup X] [AddCommGroup D] (R : J → X →+ D)
    (x h k : X) (hc : ∀ j, R j h = 0 ∨ R j k = 0) :
    Rectangle (fun j => R j) (x+h) x (x+k) (x+h+k) := by
  intro j
  rcases hc j with he | he
  · left
    simp [map_add, he]
  right
  simp [map_add, he]

variable [Fintype X] [Fintype J] [Fintype I] [DecidableEq I]

theorem four_letters {w : Word X} (h : Cancels L w) (hl : w.length = 2) :
    Glues L w 2 := by
  have hb : Stack.budget 2 = 2 := rfl
  simpa only [hl, hb] using budgeted h

theorem four_letter_decay (μ : I → Law X) (q : I → X → Circle)
    {w : Word X} (h : Cancels L w) (hl : w.length = 2) {τ : ℝ}
    (ht : 0 < τ) (hm : ∀ i x, τ ≤ (μ i).mass x) :
    joint L μ q ≤ Real.exp (-(τ^4 / 128) * ∑ i, chord (readWord (q i) w)^2) := by
  by_cases hb : 0 < joint L μ q
  · have he := one_word L μ q (four_letters L h hl) ht hm hb
    simp only [defect, ← Finset.sum_div, cost, rows, hl, loss] at he
    norm_num at he
    rw [div_mul_eq_mul_div, ← neg_div, le_div_iff₀ (pow_pos ht 4)] at he
    rw [← Real.log_le_iff_le_exp hb]
    linarith
  exact (le_of_not_gt hb).trans (Real.exp_pos _).le

end OrderedPhases.Power
