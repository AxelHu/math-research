import PairedEntropy.Core

/-! Explicit root bound without an assumed high-probability event under the tilted law. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

namespace PairedEntropy


theorem split_cost {B Δ P H E : ℝ} (hb : 0 < B) (hp : 0 < P) (hh : 0 < H)
    (he : 0 < Δ → H ≤ P*log (B/Δ) + (B/Δ)*E) :
    Δ ≤ max (B * exp (-(H/(2*P)))) (2*B*E/H) := by
  by_cases hd : 0 < Δ
  · have ht := he hd
    by_cases hs : H ≤ 2*(B/Δ)*E
    · apply le_max_of_le_right
      rw [le_div_iff₀ hh]
      rw [← mul_div_assoc, div_mul_eq_mul_div,le_div_iff₀ hd] at hs
      linarith only [hs]
    apply le_max_of_le_left
    have hx : H/(2*P) ≤ log (B/Δ) := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [ht,not_le.mp hs]
    rw [log_div hb.ne' hd.ne'] at hx
    exact (log_le_log_iff hd (mul_pos hb (exp_pos _))).mp
      (by rw [log_mul hb.ne' (exp_pos _).ne',log_exp]; linarith only [hx])
  · exact le_max_of_le_left ((le_of_not_gt hd).trans (mul_pos hb (exp_pos _)).le)

variable {Ω I K : Type*} [Fintype Ω] [Fintype I] [Fintype K] {J l m : ℕ}
  (T : Tilt Ω I J) (A : Plan l m J) (Y : ℕ → ℕ → Ω → K)

variable {d b ε p C B X Z r t eX eY eW : ℝ}

variable {F G : Type*} [Fintype F] [Fintype G]
  {source : Ω → F} {angle : ℕ → Ω → G} {noise : Ω → Prop}
  (D : Data T A Y source angle noise d b ε p C B X Z r t eX eY eW)

include D

theorem finite_energy (hg : 0 < defect l m J X Z r t C d b) :
    T.delta ≤ max (B * exp (-(defect l m J X Z r t C d b/(2*price l d b ε))))
      (2*B*errors l J X Z eX eY eW p d b / defect l m J X Z r t C d b) :=
  split_cost D.bound (price_pos l b ε D.dim) hg fun h => balance T A Y h D

theorem exp_energy {n θ a P F₀ : ℝ} (hn : 0 < n) (ht : 0 < θ) (hp : 0 < P)
    (hF : 0 ≤ F₀) (hc : price l d b ε ≤ P)
    (hg : θ*n ≤ defect l m J X Z r t C d b)
    (he : errors l J X Z eX eY eW p d b ≤ F₀*n*exp (-a*n)) :
    T.delta ≤ B * (1+2*F₀/θ) * exp (-(min (θ/(2*P)) a)*n) := by
  let u := min (θ/(2*P)) a
  have hu : u*n ≤ θ*n/(2*P) := by
    rw [← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (min_le_left _ _) hn.le
  have hf := price_pos l b ε D.dim
  have hD := (mul_pos ht hn).trans_le hg
  have hB := D.bound
  apply (finite_energy T A Y D hD).trans
  apply max_le
  · have h₁ := hu.trans ((div_le_div_of_nonneg_right hg (by positivity)).trans
      (div_le_div_of_nonneg_left hD.le (show 0 < 2*price l d b ε by positivity)
        (mul_le_mul_of_nonneg_left hc (by norm_num))))
    refine mul_le_mul (le_mul_of_one_le_right hB.le
      (le_add_of_nonneg_right (by positivity))) (exp_le_exp.mpr ?_) (exp_pos _).le (by positivity)
    rw [neg_mul]
    exact neg_le_neg h₁
  · have h₁ : errors l J X Z eX eY eW p d b ≤ F₀*n * exp (-u*n) :=
      he.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) hn.le)) (mul_nonneg hF hn.le))
    apply (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ (by positivity)) hD.le).trans
    apply (div_le_div_of_nonneg_left (by positivity) (mul_pos ht hn) hg).trans
    rw [show 2*B*(F₀*n*exp (-u*n))/(θ*n) = B*(2*F₀/θ)*exp (-u*n) by field_simp]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left zero_le_one) hB.le) (exp_pos _).le

end PairedEntropy
