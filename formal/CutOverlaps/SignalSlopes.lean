import CutOverlaps.SignalVisibility

/-! Convert a slope of point information into a charge at the
input scale. The auxiliary block length is a fixed small fraction
of the spelling length and integer rounding costs only a constant. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Signal

variable {c s χ b β : ℝ}

theorem grid_slope (pos : 0 < χ) (nn : 0 ≤ s) (lt : c < s) :
    ∃ a : ℝ, 0 < a ∧ a < χ ∧ c/a < s/χ := by
  rcases nn.eq_or_lt with h|hs
  · subst s
    exact ⟨χ/2,half_pos pos,half_lt_self pos,by
      rw [zero_div]
      exact div_neg_of_neg_of_pos lt (half_pos pos)⟩
  have r := div_pos hs pos
  have l : c/(s/χ) < χ := by
    rwa [div_lt_iff₀ r,mul_comm,div_mul_cancel₀ _ pos.ne']
  obtain ⟨a,left,right⟩ := exists_between (max_lt pos l)
  exact ⟨a,(max_lt_iff.mp left).1,right,(div_lt_iff₀ (max_lt_iff.mp left).1).mpr
    (by rw [mul_comm]; exact (div_lt_iff₀ r).mp (max_lt_iff.mp left).2)⟩

theorem slope_error {Z : ℕ → ℝ} (nn : ∀ n, 0 ≤ Z n)
    (pos : 0 < β)
    (uniform : ∀ c < s, ∃ C : ℝ, ∃ e : ℕ → ℝ, Tendsto (fun n => e n / n) atTop (𝓝 0) ∧
      ∀ᶠ n : ℕ in atTop, Z n ≤ (s-c)*((n:ℝ)+linearLevel β n)+e n+C) :
    Tendsto (fun n => Z n / n) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ neg => Eventually.of_forall fun n =>
    neg.trans_le (div_nonneg (nn n) (Nat.cast_nonneg _)),?_⟩
  intro ε live
  let δ := ε/(3*(1+β))
  have pδ : 0 < δ := by unfold δ; positivity
  have eq : δ*(3*(1+β)) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨C,e,lim,high⟩ := uniform (s-δ) (sub_lt_self s pδ)
  filter_upwards [high,lim.eventually (gt_mem_nhds (show (0:ℝ) < ε/3 by positivity)),
    line (show (0:ℝ) < ε/3 by positivity) (δ+C),eventually_gt_atTop 0] with n le he hc hn
  have pn := (Nat.cast_pos.mpr hn : (0:ℝ) < n)
  have small : e n < ε/3*n := (div_lt_iff₀ pn).mp he
  refine (div_lt_iff₀ pn).mpr ?_
  linarith only [le,small,hc,congrArg (· * (n:ℝ)) eq,
    mul_le_mul_of_nonneg_left (Signal.upper pos.le n) pδ.le]

theorem error_at_length {w : ℕ → ℝ} (lim : Tendsto (fun n => w n / n) atTop (𝓝 0))
    {k : ℕ → ℕ} (go : Tendsto k atTop atTop)
    {K : ℝ} (bound : ∀ᶠ n : ℕ in atTop, (k n:ℝ) ≤ K*n)
    (nn : ∀ n, 0 ≤ w n) :
    Tendsto (fun n => w (k n) / n) atTop (𝓝 0) := by
  have z := (lim.comp go).mul_const K
  rw [zero_mul] at z
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds z (Eventually.of_forall fun n => div_nonneg (nn (k n)) (Nat.cast_nonneg _)) ?_
  filter_upwards [bound,go.eventually (eventually_gt_atTop 0),eventually_gt_atTop 0]
    with n b pk pn
  change w (k n) / n ≤ w (k n) / k n * K
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  exact (mul_le_mul_of_nonneg_left b (nn _)).trans_eq (mul_assoc _ _ _).symm

end CutOverlaps.Signal
