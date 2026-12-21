import LocalPollard.ArcRealPhase

/-! Realization of the four-term score by actual functions on the line.
Both clipping steps use exact equalities of half-open indicators. -/

open MeasureTheory Set
noncomputable section

open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard.ArcReal

open Arc PeriodicScore

variable {P M : ℝ → ℝ} {n : ℕ} {θ r k p q a : ℝ}

def pulses (θ p k : ℝ) : ℝ → ℝ := Drift.input (bandArc θ p) k 0
def target (θ a k : ℝ) : ℝ → ℝ := Drift.output (farArc θ a) k 0

theorem pulses_band (θ p k : ℝ) : Band (pulses θ p k) :=
  Drift.input_band (arc_profile _ _) _ _

theorem target_profile (θ a k : ℝ) : Profile (target θ a k) :=
  Drift.output_profile (arc_profile _ _) _ _

theorem target_periodic (θ a : ℝ) (hr : k*r = 1) : Function.Periodic (target θ a k) r := by
  intro x
  unfold target Drift.output farArc
  rw [mul_add, hr, ← add_assoc, arc_periodic _ _]

theorem clipped_mem (hp : p ∈ Icc (0 : ℝ) 1) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    min p θ ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min hp.1 hθ.1, (min_le_left p θ).trans hp.2⟩

private theorem fold (hp : Profile P) (fp : Function.Periodic P 1)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hk : k = n + θ) (hr : k*r = 1)
    (hm : ∀ x, arc θ θ x * P x = M x) :
    (∫ x in (0 : ℝ)..1, P (k*x)) =
      (1-θ*r) * (∫ x in (0 : ℝ)..1, P x) + r * (∫ x in (0 : ℝ)..1, M x) := by
  have he := Drift.partial_period hp fp hk 0
  simp only [zero_add] at he
  rw [← cut_input hθ P] at he
  simp_rw [hm] at he
  have hn : (n : ℝ) * r = 1-θ*r := by rw [hk, add_mul] at hr; linarith only [hr]
  calc
    _ = (k * (∫ x in (0 : ℝ)..1, P (k*x))) * r := by rw [mul_right_comm, hr, one_mul]
    _ = _ := by rw [he, add_mul, mul_right_comm, hn, mul_comm (∫ x in (0 : ℝ)..1, M x)]

theorem pulses_mass (hθ : θ ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    (hk : k = n + θ) (hr : k*r = 1) :
    mass (pulses θ p k) = foldedMass θ r p := by
  rw [mass, pulses, Drift.input, integral_indicator measurableSet_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  simp only [zero_add]
  rw [fold (P := bandArc θ p) (M := bandArc θ (min p θ)) (arc_profile _ _)
      (arc_periodic _ _) hθ hk hr (cut hθ hp),
    phase_mass θ hp, phase_mass θ (clipped_mem hp hθ), foldedMass_eq, splitMass]

private theorem partial_row (hθ : θ ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (hk : k = n + θ) (hr : k*r = 1) (p a x : ℝ) :
    (∫ y in (0 : ℝ)..1, bandArc θ p x * bandArc θ q (k*y) * farArc θ a (x+k*y)) =
      (1-θ*r) * row (bandArc θ p) (bandArc θ q) (farArc θ a) x +
      r * row (bandArc θ p) (bandArc θ (min q θ)) (farArc θ a) x := by
  apply fold (section_profile (P := bandArc θ p) (Q := bandArc θ q) (T := farArc θ a)
    (arc_profile _ _) (arc_profile _ _) (arc_profile _ _) x)
    (section_periodic _ (arc_periodic _ _) (arc_periodic _ _) _) hθ hk hr
  intro y
  dsimp only
  rw [← mul_assoc, mul_left_comm, cut hθ hq]

private theorem partial_cost (hθ : θ ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1) (hk : k = n + θ) (hr : k*r = 1) :
    (∫ x in (0 : ℝ)..1, row (bandArc θ p) (bandArc θ q) (farArc θ a) (k*x)) =
      (1-θ*r)*arcCost p q a + r*arcCost (min p θ) q a := by
  rw [← phase_cost θ hp hq ha, ← phase_cost θ (clipped_mem hp hθ) hq ha]
  apply fold (row_profile (P := bandArc θ p) (Q := bandArc θ q) (T := farArc θ a)
    (arc_profile _ _) (arc_profile _ _) (arc_profile _ _))
    (row_periodic (arc_periodic _ _) _ (arc_periodic _ _)) hθ hk hr
  intro x
  unfold row
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro y _
  dsimp only
  rw [← mul_assoc, ← mul_assoc, cut hθ hp]

private theorem restrict_input (θ p k : ℝ) (f : ℝ → ℝ) :
    (∫ x, pulses θ p k x * f x) = ∫ x in (0 : ℝ)..1, bandArc θ p (k*x) * f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_indicator measurableSet_Ioc]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ Ioc (0 : ℝ) 1 <;> simp [pulses, Drift.input, Set.indicator, hx]

theorem pulses_triple (hθ : θ ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1)
    (hq : q ∈ Icc (0 : ℝ) 1) (ha : a ∈ Icc (0 : ℝ) 1) (hk : k = n + θ) (hr : k*r = 1) :
    triple (pulses θ p k) (pulses θ q k) (target θ a k) = layerCost θ r p q a := by
  have hi (b : ℝ) : IntervalIntegrable
      (fun x => row (bandArc θ p) (bandArc θ b) (farArc θ a) (k*x)) volume 0 1 :=
    ((row_profile (P := bandArc θ p) (Q := bandArc θ b) (T := farArc θ a)
      (arc_profile _ _) (arc_profile _ _) (arc_profile _ _)).comp
        (g := fun x => k*x) (by fun_prop)).ii _ _
  unfold triple
  simp_rw [mul_assoc, integral_const_mul, restrict_input]
  simp only [target, Drift.output, mul_zero, zero_add, mul_add]
  simp_rw [← intervalIntegral.integral_const_mul, ← mul_assoc, partial_row hθ hq hk hr]
  rw [intervalIntegral.integral_add ((hi q).const_mul _) ((hi (min q θ)).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      partial_cost hθ hp hq ha hk hr, partial_cost hθ hp (clipped_mem hq hθ) ha hk hr, layerCost]
  ring

end LocalPollard.ArcReal
