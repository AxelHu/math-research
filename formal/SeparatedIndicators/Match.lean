import SeparatedIndicators.Pattern
import SeparatedIndicators.Rescue

/-!
Expected supports with retained singleton mass. The terminal
inequality is exact, including the case where the second label
is less valuable than the retained mass.
-/

noncomputable section
namespace SeparatedIndicators.Obstacle
open Finset SeparatedIndicators.Window

variable {α : Type}

def score (I O : α → Prop) (R z u : ℝ) (a : α) :=
  z + reward I R a - reward O (z-u) a

theorem score_out {I O : α → Prop} {R z u : ℝ}
    (ha : ∀ a, I a → ¬ O a) {a : α} (ho : O a) :
    score I O R z u a = u := by
  have hn : ¬ I a := fun h => ha a h ho
  simp [score,reward,ho,hn]

theorem score_keep {I O : α → Prop} {R z u : ℝ}
    (hr : 0 ≤ R) {a : α} (ho : ¬O a) : z ≤ score I O R z u a := by
  by_cases hi : I a <;> simp [score,reward,hr,ho,hi]

variable [Fintype α]

theorem score_average {π : α → ℝ} {I O : α → Prop} {R z u B t w : ℝ}
    (hs : ∑ a, π a = 1) (ht : w^2+2*w*t = 1)
    (hb : B = z + chance π I*R - t*(chance π O*(w*(z-u)))) :
    ∑ a, π a*score I O R z u a = B-(w+t)*(chance π O*(w*(z-u))) := by
  simp only [score,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib]
  rw [reward_mean,reward_mean,← sum_mul,hs,hb]
  linarith only [congrArg (fun x : ℝ => x*chance π O*(z-u)) ht]

theorem terminal_mean {π : α → ℝ} {I O : α → Prop} {R z u x : ℝ}
    (ha : ∀ a, I a → ¬O a) (hr : 0 ≤ R) (hx : x ≤ z)
    (hs : ∑ a, π a*score I O R z u a = 1) :
    ∑ a, π a*max (score I O R z u a) x = 1+chance π O*max 0 (x-u) := by
  rw [← hs,← reward_mean,← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  by_cases ho : O a
  · rw [score_out ha ho]
    simp only [reward,if_pos ho]
    rcases le_total u x with h|h
    · rw [max_eq_right h,max_eq_right (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left h,max_eq_left (sub_nonpos.mpr h)]
      ring
  · rw [max_eq_left (hx.trans (score_keep hr ho))]
    simp [reward,ho]

theorem gap_mean {π : α → ℝ} {I O J L : α → Prop} {R z u T W v x : ℝ}
    (hπ : ∀ a, 0 ≤ π a) (ha : ∀ a, I a → ¬O a)
    (hj : chance π (fun a => O a ∧ L a) ≤ chance π O/5)
    (hT : 0 ≤ T) (hx : 0 ≤ x) (hu : u ≤ x*W) :
    (∑ a, π a*score I O R z u a) + 4/5*chance π O*(x*W-u) ≤
      ∑ a, π a*max (score I O R z u a) (x*score J L T W v a) := by
  classical
  let B := ∑ a, π a*score I O R z u a
  have h : B-chance π O*(0-4/5*(x*W-u)) ≤
      ∑ a, π a*max (score I O R z u a) (x*score J L T W v a) := by
    refine support_average π O L hπ (sub_nonneg.mpr hu)
      (f := score I O R z u) rfl (show _ = chance π O from rfl) ?_ ?_ ?_ ?_
    · convert hj using 1
      rw [chance]
      apply sum_congr rfl
      intro a _
      by_cases h : O a ∧ L a <;> simp [h]
    · exact fun _ _ => le_max_left _ _
    · intro a _
      rw [sub_zero]
      exact le_max_left _ _
    · intro a ho hl
      apply le_max_of_le_right
      rw [score_out ha ho]
      linarith only [mul_le_mul_of_nonneg_left (score_keep (I := J) (z := W)
        (u := v) hT hl) hx]
  unfold B at h
  linarith only [h]

theorem lifted_mean {π : α → ℝ} {I O : α → Prop} {R z u b x : ℝ}
    (hs : ∑ a, π a*score I O R z u a = 1)
    (ht : 137/1000 ≤ chance π O) (hx : 0 ≤ x) (hb : 0 ≤ b)
    (hu : b ≤ 11/10) (hl : x ≤ 25*u) :
    Real.sqrt (1+x^2*b^2) ≤
      ∑ a, π a*(score I O R z u a + reward O (3000*u^2) a) := by
  simp only [mul_add,sum_add_distrib]
  rw [hs,reward_mean]
  exact rescue_small hx hb hu ht hl

end SeparatedIndicators.Obstacle
