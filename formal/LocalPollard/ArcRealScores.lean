import LocalPollard.ArcRealWindows

/-! Realizations of the exact-period and reciprocal-mesh scores.
The threshold in each certificate is the largest possible for this test. -/

open Set
noncomputable section

open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard.ArcReal

open Arc PeriodicScore

variable {n : ℕ} {θ r k h p q a : ℝ}

/-- Loss measured with the genuine masses and triple integral. -/
def ratio (P Q T : ℝ → ℝ) (h b : ℝ) : ℝ :=
  (sharpCost (mass P) (mass Q) b - triple P Q T)/h

theorem target_block (θ : ℝ) (ha : a ∈ Icc (0 : ℝ) 1) (hr : k*r = 1) (u : ℝ) :
    block (target θ a k) u r = a*r := by
  have hi := intervalIntegral.smul_integral_comp_mul_left (a := u) (b := u+r) (farArc θ a) k
  rw [smul_eq_mul, mul_add, hr, farArc, arc_full ha] at hi
  have hn : k ≠ 0 := left_ne_zero_of_mul_eq_one hr
  unfold block target Drift.output farArc
  simp only [mul_zero, zero_add]
  apply mul_left_cancel₀ hn
  rw [hi, mul_left_comm, hr, mul_one]

theorem ratio_eq (hθ : θ ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1) (hk : k = n + θ)
    (hr : k*r = 1) (h b : ℝ) :
    ratio (pulses θ p k) (pulses θ q k) (target θ a k) h b = layerGap θ r p q a b/h := by
  rw [ratio, pulses_mass hθ hp hk hr, pulses_mass hθ hq hk hr,
    pulses_triple hθ hp hq ha hk hr]
  rfl

theorem exact_tested (ha : a ∈ Icc (0 : ℝ) 1) (hh : h ∈ Ioc (0 : ℝ) 1)
    (hk : k*h = 1) (θ b : ℝ) : Tested (target θ a k) h b ↔ b ≤ a := by
  rw [tested_iff ha (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
    hh (by rwa [add_zero]) θ b, add_zero, max_eq_right (sub_nonpos.mpr ha.2),
    add_zero, add_zero, div_one]

theorem short_scale (hθ : θ ∈ Icc (0 : ℝ) 1) (hh : 0 < h) (hn : (n : ℝ)*h = 1) :
    ((n : ℝ)+θ) * shortPeriod θ h = 1 := by
  have hd : 0 < 1+θ*h := by linarith only [mul_nonneg hθ.1 hh.le]
  rw [shortPeriod, ← mul_div_assoc, add_mul, hn, div_self hd.ne']

theorem short_tested (hθ : θ ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1)
    (hh : h ∈ Ioc (0 : ℝ) 1) (hn : (n : ℝ)*h = 1) (b : ℝ) :
    Tested (target θ a (n+θ)) h b ↔ b ≤ PeriodicScore.window θ h a := by
  have hd : θ*h ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hθ.1 hh.1.le, (mul_le_of_le_one_left hh.1.le hθ.2).trans hh.2⟩
  exact tested_iff ha hd hh (by rw [add_mul, hn] : ((n : ℝ)+θ)*h = 1+θ*h) θ b

/-- Any point of the full-period parameter cube, with actual period h. -/
theorem exact_realize (hθ : θ ∈ Icc (0 : ℝ) 1) (hh : h ∈ Ioc (0 : ℝ) 1)
    (hn : ((n : ℝ)+θ)*h = 1)
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1) :
    ∃ P Q T : ℝ → ℝ, Band P ∧ Band Q ∧ Profile T ∧ Function.Periodic T h ∧
      Tested T h a ∧ mass P = foldedMass θ h p ∧ mass Q = foldedMass θ h q ∧
      triple P Q T = layerCost θ h p q a ∧ ratio P Q T h a = exactRatio θ h p q a :=
  ⟨pulses θ p (n+θ), pulses θ q (n+θ), target θ a (n+θ),
    pulses_band _ _ _, pulses_band _ _ _, target_profile _ _ _,
    target_periodic _ _ hn, (exact_tested ha hh hn θ a).mpr le_rfl,
    pulses_mass hθ hp (n := n) rfl hn, pulses_mass hθ hq (n := n) rfl hn,
    pulses_triple hθ hp hq ha (n := n) rfl hn, ratio_eq hθ hp hq ha (n := n) rfl hn h a⟩

/-- Any point of the shortened-period parameter cube on a reciprocal mesh. -/
theorem short_realize (hθ : θ ∈ Icc (0 : ℝ) 1) (hh : h ∈ Ioc (0 : ℝ) 1)
    (hn : (n : ℝ)*h = 1)
    (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1) :
    let r := shortPeriod θ h
    ∃ P Q T : ℝ → ℝ, Band P ∧ Band Q ∧ Profile T ∧ Function.Periodic T r ∧
      Tested T h (PeriodicScore.window θ h a) ∧ mass P = foldedMass θ r p ∧ mass Q = foldedMass θ r q ∧
      triple P Q T = layerCost θ r p q a ∧ ratio P Q T h (PeriodicScore.window θ h a) = shortRatio θ h p q a := by
  have hr := short_scale hθ hh.1 hn
  exact ⟨pulses θ p (n+θ), pulses θ q (n+θ), target θ a (n+θ),
    pulses_band _ _ _, pulses_band _ _ _, target_profile _ _ _,
    target_periodic _ _ hr, (short_tested hθ ha hh hn _).mpr le_rfl,
    pulses_mass hθ hp (n := n) rfl hr, pulses_mass hθ hq (n := n) rfl hr,
    pulses_triple hθ hp hq ha (n := n) rfl hr,
    ratio_eq hθ hp hq ha (n := n) rfl hr h (PeriodicScore.window θ h a)⟩

end LocalPollard.ArcReal
