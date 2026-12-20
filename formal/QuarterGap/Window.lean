import QuarterGap.Average

/-! A finite adaptive window. The information terms use natural logs,
so the length of a k-bit window in these units is k log 2. -/

noncomputable section

namespace QuarterGap

open Real Finset

variable {A B I J : Type*} [Fintype A] [Fintype B] [DecidableEq I] [DecidableEq J]

theorem adaptive_window (P : Law A) (M : Law B) (X : A → I) (Z : B → A → J)
    (k : ℕ) {r e w : ℝ} (hr : r ≤ 1) (he : 0 ≤ e) (hw : 0 ≤ w) (b : Finset A)
    (H : ∀ a, a ∉ b → Nonempty (Shells P M X Z k r e a)) :
    let f := r - w
    bits k * f + (1-f) * P.entropy X -
      (loss e k + log (k+1) + P.weight b * bits k +
        (1-f) * ((univ.image X).card * exp (-bits k))) ≤
      M.avg (fun m => P.entropy (Z m)) - w * P.avg (fun a => bits (P.bucket X k a)) := by
  have hh := average_estimate P M X Z k hr he b H
  have h₀ : 0 ≤ 1 - (r-w) := by linarith
  have hu := mul_le_mul_of_nonneg_left (P.bucket_mean X k) h₀
  dsimp only
  linarith

end QuarterGap
