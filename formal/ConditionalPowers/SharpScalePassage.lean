import ConditionalPowers.SharpNullSlope

/-!
Passing from estimates on a sequence of radii to all small radii.
The sequence can vary with the point and with the requested accuracy.
The logarithmic gaps must tend to zero in relative size.
-/

noncomputable section
namespace ConditionalPowers.SharpScalePassage

open MeasureTheory Metric Set Filter Topology Real
open scoped ENNReal
open FibreMeasure SharpNullSlope

def Scales (r : ℕ → ℝ) : Prop :=
  Tendsto r atTop (𝓝[>] 0) ∧
  Tendsto (fun n => log (r n) / log (r (n+1))) atTop (𝓝 1)

variable (σ : Measure ℝ) [IsFiniteMeasure σ]

/-- Lower estimates on the sequence suffice. Choose consecutive radii
straddling the target by the first crossing, without monotonicity. -/
theorem interpolate {z : ℝ} (hz : z ∈ σ.support) {b B : ℝ} (hb : 0 ≤ b) (lt : b < B)
    {r : ℕ → ℝ} (hr : Scales r)
    (hs : ∀ᶠ n in atTop, B ≤ localSlope σ z (r n)) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, b < localSlope σ z t := by
  have lim : Tendsto r atTop (𝓝 0) := hr.1.mono_right nhdsWithin_le_nhds
  have hp : ∀ᶠ n in atTop, 0 < r n := hr.1.eventually self_mem_nhdsWithin
  have gap : ∀ᶠ n in atTop, b < B * (log (r n) / log (r (n+1))) :=
    (hr.2.const_mul B).eventually_const_lt (by simpa using lt)
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    (hp.and ((lim.eventually_lt_const zero_lt_one).and (gap.and hs)))
  have rp : 0 < r N := (hN N le_rfl).1
  filter_upwards [self_mem_nhdsWithin,
    (gt_mem_nhds rp : Iio (r N) ∈ 𝓝 0).filter_mono nhdsWithin_le_nhds] with t ht ht'
  have tp : 0 < t := ht
  have tn : t < r N := ht'
  have below : ∃ j : ℕ, r (N+j) ≤ t := by
    obtain ⟨m,hm⟩ := eventually_atTop.mp (lim.eventually_lt_const tp)
    exact ⟨m,(hm (N+m) (by omega)).le⟩
  have lo := Nat.find_spec below
  cases h : Nat.find below with
  | zero =>
    rw [h,Nat.add_zero] at lo
    exact (tn.not_ge lo).elim
  | succ j =>
    rw [h,← Nat.add_assoc] at lo
    have hi : t < r (N+j) :=
      lt_of_not_ge (Nat.find_min below (show j < Nat.find below by omega))
    obtain ⟨p,u,g,s⟩ := hN (N+j) (by omega)
    obtain ⟨p',u',_⟩ := hN (N+j+1) (by omega)
    have bt : 0 < σ.real (ball z t) :=
      ENNReal.toReal_pos ((Measure.mem_support_iff_forall _).mp hz _
        (ball_mem_nhds _ tp)).ne' (measure_ne_top _ _)
    rw [← mul_div_assoc,lt_div_iff_of_neg (log_neg p' u')] at g
    rw [localSlope,le_div_iff_of_neg (log_neg p u)] at s
    rw [localSlope,lt_div_iff_of_neg (log_neg tp (hi.trans u))]
    calc
      log (σ.real (ball z t)) ≤ log (σ.real (ball z (r (N+j)))) :=
        log_le_log bt (measureReal_mono (ball_subset_ball hi.le))
      _ ≤ B * log (r (N+j)) := s
      _ < b * log (r (N+j+1)) := g
      _ ≤ b * log t := mul_le_mul_of_nonneg_left (log_le_log p' lo) hb

/-- A summable budget for the failed scale tests at each accuracy.
Radii may depend on the accuracy. The exceptional tests need not be
measurable since the budget uses outer measure. -/
theorem of_budgets (ε : ℕ → ℝ) (lim : Tendsto ε atTop (𝓝 0))
    (budget : ∀ j, ∃ r : ℕ → ℝ, Scales r ∧
      (∑' n, σ {z | localSlope σ z (r n) < 1 - ε j}) ≠ ∞) :
    Lower σ := by
  choose r rr fin using budget
  have hall : ∀ᵐ z ∂σ, ∀ j : ℕ, ∀ᶠ n in atTop,
      1 - ε j ≤ localSlope σ z (r j n) := by
    rw [ae_all_iff]
    intro j
    filter_upwards [ae_eventually_notMem (fin j)] with z hz
    exact hz.mono fun _ h => le_of_not_gt h
  filter_upwards [hall,Measure.support_mem_ae (μ:=σ)] with z hz hs
  intro b hb
  have cut : max b 0 < 1 := max_lt hb zero_lt_one
  obtain ⟨j,hj⟩ := (lim.eventually_lt_const (sub_pos.mpr cut)).exists
  have h := interpolate σ hs (le_max_right b 0)
    (show max b 0 < 1 - ε j by linarith) (rr j) (hz j)
  exact h.mono fun _ ht => lt_of_le_of_lt (le_max_left b 0) ht

end ConditionalPowers.SharpScalePassage
