import LocalPollard.MeshWitnessCost

/-! A single real-line realization works on either side of the exact-period
regime. The parameter d is the difference of the two frequencies. -/

open Set
noncomputable section

open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard.MeshWitness

open ArcReal PeriodicScore

def pulseInput (m : ℕ) (a : ℝ) := pulses (phase a) (base a) (m+phase a)
def pulseTest (m : ℕ) (a : ℝ) := target (phase a) a (m+phase a)
def pulseLevel (a d h : ℝ) := a*(1-d*shortPeriod d h)
def pulseRatio (m : ℕ) (a d h : ℝ) :=
  ratio (pulseInput m a) (pulseInput m a) (pulseTest m a) h (pulseLevel a d h)

variable {m : ℕ} {a d h : ℝ}

private theorem unit_a (ha : a ∈ Icc (0 : ℝ) (1/2)) : a ∈ Icc (0 : ℝ) 1 :=
  ⟨ha.1, by linarith only [ha.2]⟩

private theorem unit_d (ha : a ∈ Icc (0 : ℝ) (1/2)) (hd : d ∈ Icc (0 : ℝ) (1-a)) :
    d ∈ Icc (0 : ℝ) 1 :=
  ⟨hd.1,by linarith only [hd.2,ha.1]⟩

theorem pulse_scale (hd : 0 ≤ d) (hh : 0 < h)
    (hk : ((m : ℝ)+phase a)*h = 1+d*h) :
    ((m : ℝ)+phase a)*shortPeriod d h = 1 := by
  rw [shortPeriod,← mul_div_assoc,hk,div_self (by positivity : 1+d*h ≠ 0)]

theorem pulse_level (hd : d ∈ Icc (0 : ℝ) (1-a)) (hh : h ∈ Ioc (0 : ℝ) 1) :
    pulseLevel a d h = PeriodicScore.window d h a := by
  exact (window_unsaturated hd.1 hh.1.le
    (by linarith only [hd.2,mul_le_of_le_one_right hd.1 hh.2])).symm

/-- The threshold is the true minimum of the normalized sliding integrals. -/
theorem pulse_witness (ha : a ∈ Icc (0 : ℝ) (1/2)) (hd : d ∈ Icc (0 : ℝ) (1-a))
    (hh : h ∈ Ioc (0 : ℝ) 1) (hk : ((m : ℝ)+phase a)*h = 1+d*h) :
    let r := shortPeriod d h
    let b := pulseLevel a d h
    Band (pulseInput m a) ∧ Profile (pulseTest m a) ∧
      Function.Periodic (pulseTest m a) r ∧ b ∈ Icc (0 : ℝ) 1 ∧
      Tested (pulseTest m a) h b ∧ (∀ t : ℝ, Tested (pulseTest m a) h t ↔ t ≤ b) ∧
      mass (pulseInput m a) = base a+r*(phase a)^2 ∧
      triple (pulseInput m a) (pulseInput m a) (pulseTest m a) =
        (1-phase a*r)^2*a^2 + r*(1-phase a*r)*a^2/2 := by
  have hr := pulse_scale hd.1 hh.1 hk
  have hθ := unit_a (phase_mem ha)
  have hd' := unit_d ha hd
  have hdv : d*h ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hd.1 hh.1.le,(mul_le_of_le_one_left hh.1.le hd'.2).trans hh.2⟩
  have ht (t : ℝ) : Tested (pulseTest m a) h t ↔ t ≤ pulseLevel a d h := by
    rw [pulse_level hd hh]
    exact tested_iff (unit_a ha) hdv hh hk (phase a) t
  have hb : pulseLevel a d h ∈ Icc (0 : ℝ) 1 := by
    rw [pulse_level hd hh]
    have hu := window_le hd' ⟨hh.1.le,hh.2⟩ (unit_a ha)
    exact ⟨hu.1,hu.2.trans (unit_a ha).2⟩
  have hp := base_mem ha
  exact ⟨pulses_band _ _ _,target_profile _ _ _,target_periodic _ _ hr,hb,
    (ht _).mpr le_rfl,ht,(pulses_mass hθ hp (n := m) rfl hr).trans (fold_base ha.1 _),
    (pulses_triple hθ hp hp (unit_a ha) (n := m) rfl hr).trans (cost_base ha _)⟩

theorem pulse_ratio_eq (ha : a ∈ Icc (0 : ℝ) (1/2)) (hd : d ∈ Icc (0 : ℝ) (1-a))
    (hh : h ∈ Ioc (0 : ℝ) 1) (hk : ((m : ℝ)+phase a)*h = 1+d*h)
    (hop : 4*a*(1-phase a+d) = 1) :
    let r := shortPeriod d h
    pulseRatio m a d h = (1-d*r)*(a/4+r*residual a d) := by
  have hr := pulse_scale hd.1 hh.1 hk
  have hd' := unit_d ha hd
  have hrm := (shortPeriod_bounds hd' ⟨hh.1.le,hh.2⟩).1
  have he : shortPeriod d h*(1+d*h) = h := div_mul_cancel₀ _ (by
    linarith only [mul_nonneg hd.1 hh.1.le] : 1+d*h ≠ 0)
  dsimp only [pulseRatio,pulseInput,pulseTest,pulseLevel]
  rw [ratio_eq (unit_a (phase_mem ha)) (base_mem ha) (base_mem ha)
    (unit_a ha) (n := m) rfl hr,gap_base ha hd' hrm hop]
  apply (div_eq_iff hh.1.ne').mpr
  linear_combination (a/4+shortPeriod d h*residual a d) * he

theorem pulse_ratio_bounds (ha : a ∈ Icc (0 : ℝ) (1/2)) (hd : d ∈ Icc (0 : ℝ) (1-a))
    (hh : h ∈ Ioc (0 : ℝ) 1) (hk : ((m : ℝ)+phase a)*h = 1+d*h)
    (hop : 4*a*(1-phase a+d) = 1) :
    |pulseRatio m a d h - a/4| ≤ 3*h/8 := by
  have hd' := unit_d ha hd
  obtain ⟨hr,hrh,_⟩ := shortPeriod_bounds hd' ⟨hh.1.le,hh.2⟩
  have hdr := mul_le_of_le_one_left hr.1 hd'.2
  have hr' : 0 ≤ 1-d*shortPeriod d h := sub_nonneg.mpr (hdr.trans hr.2)
  have hru : 1-d*shortPeriod d h ≤ 1 := sub_le_self _ (mul_nonneg hd.1 hr.1)
  have hc : |(1-d*shortPeriod d h)*residual a d| ≤ 1/4 := by
    rw [abs_mul,abs_of_nonneg hr']
    exact (mul_le_of_le_one_left (abs_nonneg _) hru).trans (residual_bounds ha hd')
  have hu : |d*a/4| ≤ 1/8 := by
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hd.1 ha.1) (by norm_num))]
    linarith only [mul_le_of_le_one_left ha.1 hd'.2,ha.2]
  have hb : |(1-d*shortPeriod d h)*residual a d - d*a/4| ≤ 3/8 :=
    (abs_sub _ _).trans (by linarith only [hc,hu])
  rw [pulse_ratio_eq ha hd hh hk hop,
    show (1-d*shortPeriod d h)*(a/4+shortPeriod d h*residual a d) - a/4 =
      shortPeriod d h*((1-d*shortPeriod d h)*residual a d - d*a/4) by ring,
    abs_mul,abs_of_nonneg hr.1]
  exact (mul_le_mul hrh hb (abs_nonneg _) hh.1.le).trans (by ring_nf; exact le_rfl)

end LocalPollard.MeshWitness
