import PlaneGap.Information

/-! The unconditional comparison with information conditioned on a label. -/

noncomputable section

namespace PlaneGap

open Finset Real

namespace Law

variable {A B C : Type*} [Fintype A] [Fintype C] [DecidableEq C]

def event (d : A → C) (c : C) (x : A) : Bool := decide (d x = c)

omit [DecidableEq C] in
theorem avg_swap (P : Law A) (R : Law C) (f : A → C → ℝ) :
    P.avg (fun x => R.avg (f x)) = R.avg (fun c => P.avg (fun x => f x c)) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem disintegrate (P : Law A) (d : A → C)
    (h : ∀ c, 0 < P.mass (event d c)) (f : A → ℝ) :
    P.avg f = ∑ c, P.mass (event d c) * (P.given _ (h c)).avg f := by
  simp only [given_avg, mul_div_cancel₀ _ (h _).ne']
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  simp [weight, event, ite_mul]

omit [Fintype C] in
theorem given_eq (P : Law A) (d : A → C) (c : C)
    (h : 0 < P.mass (event d c)) {f g : A → ℝ}
    (he : ∀ x, d x = c → f x = g x) :
    (P.given _ h).avg f = (P.given _ h).avg g := by
  rw [given_avg,given_avg]
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases hx : d x = c
  · rw [he x hx]
  · simp [weight,event,hx]

variable [Fintype B] [DecidableEq B]

theorem given_cost {m : ℕ} (P : Law A) (d : A → C) (F : View A B)
    (h : ∀ c, 0 < P.mass (event d c))
    {w : ℕ → A → ℝ} (hw : Predictable F w) (G : Groups m) :
    ∑ j ∈ range m, P.avg (fun x =>
      (portion (P.logPosterior (event d (d x)) F) w (G.left j) (G.right j) x) ^ 2) ≤
      ∑ c, 160 * √(P.mass (event d c)) := by
  simp_rw [P.disintegrate d h]
  rw [sum_comm]
  apply sum_le_sum
  intro c _
  rw [← mul_sum]
  have he (j : ℕ) :
      (P.given _ (h c)).avg (fun x =>
        (portion (P.logPosterior (event d (d x)) F) w (G.left j) (G.right j) x) ^ 2) =
      (P.given _ (h c)).avg (fun x =>
        (portion (P.logPosterior (event d c) F) w (G.left j) (G.right j) x) ^ 2) := by
    apply P.given_eq d c
    intro x hx
    dsimp only
    rw [hx]
  simp_rw [he]
  apply le_trans (mul_le_mul_of_nonneg_left
      (P.posterior_bound _ F (h c) hw G) (h c).le)
  rw [← mul_div_assoc, div_le_iff₀ (sqrt_pos.2 (h c))]
  nlinarith [sq_sqrt (h c).le]

end Law

end PlaneGap
