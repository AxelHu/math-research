import CriticalPartners.Budget
import CriticalPartners.Certificate
import CriticalPartners.Linear

/-! The sign test at all sufficiently large levels. The hypotheses on g
are exactly the scalar properties supplied by the finite-scale diagonal. -/

noncomputable section

namespace CriticalPartners

open Filter Real
open scoped Topology

structure SourceBudget (g : ℕ → ℝ) : Prop where
  pos : ∀ n : ℕ, 0 < n → 0 < g n
  decreasing : ∀ i j : ℕ, 0 < i → i ≤ j → g j / j ≤ g i / i
  sublinear : Tendsto (fun i : ℕ => g i / i) atTop (𝓝 0)
  cost : ∀ᶠ n : ℕ in atTop, (log n / log 2) ^ 2 ≤ g n

/-- Clipping the finite initial range has no effect on the rate test. -/
def ratio (g : ℕ → ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1 else min 1 (g n / n)

namespace SourceBudget

variable {g : ℕ → ℝ}

theorem ratio_le (g : ℕ → ℝ) (n : ℕ) : ratio g n ≤ 1 := by
  unfold ratio
  split
  · exact le_rfl
  · exact min_le_left ..

theorem ratio_pos (hg : SourceBudget g) (n : ℕ) : 0 < ratio g n := by
  unfold ratio
  split
  · exact zero_lt_one
  · rename_i hn
    have hp := Nat.pos_of_ne_zero hn
    exact lt_min zero_lt_one (div_pos (hg.pos n hp) (by positivity))

theorem ratio_antitone (hg : SourceBudget g) : Antitone (ratio g) := by
  intro i j hij
  by_cases hi : i = 0
  · simpa [hi, ratio] using ratio_le g j
  have hj : j ≠ 0 := by omega
  simp only [ratio, if_neg hi, if_neg hj]
  exact min_le_min le_rfl (hg.decreasing i j (Nat.pos_of_ne_zero hi) hij)

theorem ratio_tail (hg : SourceBudget g) :
    ∀ᶠ n : ℕ in atTop, ratio g n = g n / n := by
  filter_upwards [hg.sublinear.eventually_lt_const zero_lt_one,
    eventually_gt_atTop 0] with i hi hi'
  exact (if_neg hi'.ne').trans (min_eq_right hi.le)

theorem ratio_relation (hg : SourceBudget g) :
    ∀ᶠ n : ℕ in atTop, g n = (n : ℝ) * ratio g n := by
  filter_upwards [hg.ratio_tail, eventually_gt_atTop 0] with i hi hi'
  rw [hi, mul_div_cancel₀ _ (by positivity : (i : ℝ) ≠ 0)]

theorem ratio_limit (hg : SourceBudget g) : Tendsto (ratio g) atTop (𝓝[>] 0) := by
  exact tendsto_nhdsWithin_iff.mpr
    ⟨hg.sublinear.congr' (EventuallyEq.symm hg.ratio_tail), Eventually.of_forall hg.ratio_pos⟩

end SourceBudget

def costs (D : ℕ) (g : ℕ → ℝ) (δ M : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ 0 < deviation δ (ratio g) n ∧
    M * g n ≤ deviation δ (ratio g) n ∧
    M * g n ≤ deviation δ (ratio g) n ^ 2 / (16 * ((n : ℝ) * D))

/-- All windows occupying a fixed positive proportion of the scale,
without choosing the proportion when constructing the free positions. -/
def LargeWindows (D : ℕ) (t τ : ℝ) (g : ℕ → ℝ) (q : ℝ → ℝ) (s : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ M : ℝ, ∀ᶠ n : ℕ in atTop, costs D g δ M n ∧
    ∀ j : ℕ, j ≤ n → δ * n ≤ ((n - j : ℕ) : ℝ) →
      Certificate (array (rate D t τ (ratio g)) (probability q (ratio g)) j n) s
        ((n - j : ℕ) * t) (deviation δ (ratio g) n) ((n : ℝ) * D)

theorem all_windows {D : ℕ} {g : ℕ → ℝ} (hg : SourceBudget g)
    {t τ s : ℝ} {q : ℝ → ℝ} (ht : 0 ≤ t) (ht' : t < D)
    (hq : AnalyticAt ℝ q 0) (hq₀ : q 0 = 2⁻¹) (hτ : |τ| = 1) (hs : |s| = 1)
    (hside : GermSide (fun x => excess t x (q x)) τ s) :
    LargeWindows D t τ g q s := by
  obtain ⟨C, hC, h⟩ := analytic_certificate hg.ratio_limit hg.ratio_antitone
    hg.ratio_pos (SourceBudget.ratio_le g) ht ht' hq hq₀ hτ hs hside
  intro δ hδ M
  have hD : 0 < D := by exact_mod_cast (lt_of_le_of_lt ht ht')
  filter_upwards [eventual_budget hg.ratio_limit hg.ratio_relation hg.cost hδ hC hD M]
    with n hn
  obtain ⟨hn', ha, h₁, h₂, h₃⟩ := hn
  exact ⟨⟨hn', ha, h₁, h₂⟩, fun j hj hgap =>
    h j n (width n) _ hj hn' (width_covers n) ha (h₃ j hgap)⟩

/-- All c, both signs of the perturbation, and both threshold endpoints. -/
theorem linear_windows {D : ℕ} {g : ℕ → ℝ} (hg : SourceBudget g)
    {t τ : ℝ} (ht : 0 < t) (ht' : t < D) (hτ : |τ| = 1) (c : ℝ) :
    LargeWindows D t τ g (linear t c) (biasSign c) :=
  all_windows hg ht.le ht' (linear_analytic t c) (linear_origin t c) hτ
    (biasSign_abs c) (linear_sign ht τ c)

end CriticalPartners
