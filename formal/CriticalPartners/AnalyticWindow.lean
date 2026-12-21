import CriticalPartners.Window

/-! One deterministic schedule works for every analytic germ.
The harmless clipping of the rate handles arbitrary finite initial values. -/

noncomputable section

namespace CriticalPartners

open Filter Real
open scoped Topology

def rate (D : ℕ) (t τ : ℝ) (ρ : ℕ → ℝ) (i : ℕ) : ℝ :=
  min D (max 0 (t + slow (ρ i) ^ 2 + τ * guard (ρ i)))

def probability (q : ℝ → ℝ) (ρ : ℕ → ℝ) (i : ℕ) : ℝ :=
  min (3/4) (max (1/4) (q (slow (ρ i))))

def weight (p : ℕ → ℝ) (i : ℕ) : ℝ := bits (p i)

theorem rate_nonneg (D : ℕ) (t τ : ℝ) (ρ : ℕ → ℝ) (i : ℕ) : 0 ≤ rate D t τ ρ i :=
  le_min (Nat.cast_nonneg D) (le_max_left ..)

theorem rate_bound (D : ℕ) (t τ : ℝ) (ρ : ℕ → ℝ) (i : ℕ) : rate D t τ ρ i ≤ D :=
  min_le_left ..

theorem probability_domain (q : ℝ → ℝ) (ρ : ℕ → ℝ) (i : ℕ) :
    1/4 ≤ probability q ρ i ∧ probability q ρ i ≤ 3/4 :=
  ⟨le_min (by norm_num) (le_max_left ..), min_le_left ..⟩

variable {ρ : ℕ → ℝ} {t τ s : ℝ} {D : ℕ} {q : ℝ → ℝ}

theorem probability_tail (hr : Tendsto ρ atTop (𝓝[>] 0)) (hq : AnalyticAt ℝ q 0)
    (hq₀ : q 0 = 2⁻¹) : ∀ᶠ i in atTop, probability q ρ i = q (slow (ρ i)) := by
  have h := hq.continuousAt.tendsto.comp (slow_limit hr)
  rw [hq₀] at h
  filter_upwards [h.eventually_const_lt (show (1 : ℝ)/4 < 2⁻¹ by norm_num),
    h.eventually_lt_const (show (2 : ℝ)⁻¹ < 3/4 by norm_num)] with i hi hj
  exact (congrArg (min (3/4 : ℝ)) (max_eq_right hi.le)).trans (min_eq_right hj.le)

theorem rate_tail (hr : Tendsto ρ atTop (𝓝[>] 0)) (ht : 0 ≤ t) (ht' : t < D)
    (hτ : |τ| = 1) : ∀ᶠ i in atTop, rate D t τ ρ i =
      t + slow (ρ i) ^ 2 + τ * guard (ρ i) := by
  have hg := (tendsto_nhdsWithin_iff.mp (guard_limit hr))
  have htend : Tendsto (fun i => t + slow (ρ i) ^ 2 + τ * guard (ρ i)) atTop (𝓝 t) := by
    simpa using ((tendsto_const_nhds (x := t)).add ((slow_limit hr).pow 2)).add
      (hg.1.const_mul τ)
  have hlo : τ ≥ -1 := (abs_le.mp hτ.le).1
  filter_upwards [htend.eventually_lt_const ht', hg.2,
    guard_below_powers hr 2 1 (by norm_num)] with i hi hv hs
  unfold rate
  have h₀ : 0 ≤ t + slow (ρ i) ^ 2 + τ * guard (ρ i) := by
    linarith only [ht, hs, mul_le_mul_of_nonneg_right hlo (le_of_lt hv)]
  rw [max_eq_right h₀, min_eq_right hi.le]

theorem slow_antitone (hm : Antitone ρ) (hp : ∀ i, 0 < ρ i) (hb : ∀ i, ρ i ≤ 1) :
    Antitone (fun i => slow (ρ i)) := by
  intro i j hij
  apply inv_anti₀
  · unfold time
    linarith [log_nonpos (hp i).le (hb i)]
  · exact sub_le_sub le_rfl (log_le_log (hp j) (hm hij))

theorem guard_antitone (hm : Antitone ρ) (hp : ∀ i, 0 < ρ i) :
    Antitone (fun i => guard (ρ i)) :=
  fun _ j hij => rpow_le_rpow (hp j).le (hm hij) (by norm_num)

/-- For a prescribed analytic germ the same sign bounds every interval.
It applies to the moving final windows in the positive case and to all
whole prefixes in the negative case. -/
theorem analytic_window (hr : Tendsto ρ atTop (𝓝[>] 0))
    (hm : Antitone ρ) (hp : ∀ i, 0 < ρ i) (hb : ∀ i, ρ i ≤ 1)
    (ht : 0 ≤ t) (ht' : t < D) (hq : AnalyticAt ℝ q 0) (hq₀ : q 0 = 2⁻¹)
    (hτ : |τ| = 1) (hs : |s| = 1)
    (hside : GermSide (fun x => excess t x (q x)) τ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ j n L : ℕ, j ≤ n → n ≤ 2 ^ L →
      ((n - j : ℕ) : ℝ) * guard (ρ n) / 2 - (D * (L : ℝ) ^ 2 + C) ≤
        s * (window (rate D t τ ρ) (weight (probability q ρ)) j n - (n - j : ℕ) * t) := by
  have hdom (i : ℕ) : |weight (probability q ρ) i| ≤ 1 := by
    obtain ⟨h₁, h₂⟩ := probability_domain q ρ i
    unfold weight
    rw [abs_of_nonneg (bits_nonneg (by linarith) (by linarith))]
    exact bits_le_one _
  apply signed_window (rate_nonneg D t τ ρ) (rate_bound D t τ ρ)
    hdom hs (guard_antitone hm hp)
  · refine finite_variation (analytic_bits hq hq₀) (slow_limit hr)
      (slow_antitone hm hp hb) (fun i => ?_) ?_
    · apply inv_nonneg.mpr
      unfold time
      linarith [log_nonpos (hp i).le (hb i)]
    · exact (probability_tail hr hq hq₀).mono (fun _ hi => congrArg bits hi)
  · filter_upwards [eventual_rate_of_analytic hr hq hq₀ hτ hs hside, rate_tail hr ht ht' hτ,
      probability_tail hr hq hq₀] with i hg hw hq'
    unfold weight
    rwa [hw, hq']

end CriticalPartners
