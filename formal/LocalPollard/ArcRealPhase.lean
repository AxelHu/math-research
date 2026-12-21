import LocalPollard.Drift
import LocalPollard.PeriodicScoreLimits

/-! Simultaneous centering for full and incomplete periods. The last phase
interval is (0,θ]. Intersecting any input arc with it shortens the arc
without moving its center. The same opposite test works for all four pairs. -/

open MeasureTheory Set
noncomputable section

open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard.ArcReal

open Arc PeriodicScore

variable {P Q T : ℝ → ℝ} {θ p q a : ℝ}

theorem arcCost_eq (p q a : ℝ) : arcCost p q a = sharpCost p q a := rfl

def bandArc (θ p : ℝ) : ℝ → ℝ := arc p ((θ+p)/2)
def farArc (θ a : ℝ) : ℝ → ℝ := arc a (θ+(a-1)/2)

private theorem nested (hpq : p ≤ q) (hq : q ≤ 1) (θ x : ℝ) :
    bandArc θ p x * bandArc θ q x = bandArc θ p x := by
  unfold bandArc arc
  by_cases hp : Int.fract ((θ+p)/2-x) < p
  · let w := (θ+p)/2-x
    have hw : Int.fract w < p := hp
    have hf : Int.fract ((θ+q)/2-x) = Int.fract w + (q-p)/2 := by
      rw [show (θ+q)/2-x = (Int.fract w + (q-p)/2) + (⌊w⌋ : ℝ) by
        unfold Int.fract w
        ring, Int.fract_add_intCast]
      exact Int.fract_eq_self.mpr ⟨by linarith only [hpq, Int.fract_nonneg w],
        by linarith only [hw, hpq, hq]⟩
    rw [if_pos hp, if_pos (by linarith only [hf, hw, hpq] : Int.fract ((θ+q)/2-x) < q),
      mul_one]
  · rw [if_neg hp, zero_mul]

theorem cut (hθ : θ ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    arc θ θ x * bandArc θ p x = bandArc θ (min p θ) x := by
  rw [show arc θ θ = bandArc θ θ by unfold bandArc; rw [show (θ+θ)/2 = θ by ring]]
  rcases le_total p θ with h | h
  · rw [min_eq_left h, mul_comm, nested h hθ.2]
  · rw [min_eq_right h, nested h hp.2]

theorem phase_mass (θ : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..1, bandArc θ p x) = p := by
  simpa only [zero_add, bandArc] using arc_full hp ((θ+p)/2) 0

theorem section_profile (hp : Profile P) (hq : Profile Q) (ht : Profile T) (x : ℝ) :
    Profile (fun y => P x * Q y * T (x+y)) where
  meas := (measurable_const.mul hq.meas).mul (ht.meas.comp (measurable_const.add measurable_id))
  nn y := mul_nonneg (mul_nonneg (hp.nn x) (hq.nn y)) (ht.nn _)
  top y := by
    refine (mul_le_of_le_one_right (mul_nonneg (hp.nn x) (hq.nn y)) (ht.top _)).trans ?_
    exact (mul_le_of_le_one_right (hp.nn x) (hq.top y)).trans (hp.top x)

theorem section_periodic (P : ℝ → ℝ)
    (fq : Function.Periodic Q 1) (ft : Function.Periodic T 1) (x : ℝ) :
    Function.Periodic (fun y => P x * Q y * T (x+y)) 1 := by
  intro y
  simp only [fq y, ← add_assoc x y, ft (x+y)]

private theorem phase_shift (hp : Profile P) (fp : Function.Periodic P 1) (s : ℝ) :
    (∫ x in (0 : ℝ)..1, P (x+s)) = ∫ x in (0 : ℝ)..1, P x := by
  rw [intervalIntegral.integral_comp_add_right, zero_add, add_comm 1, full_period hp fp]

private theorem phase_row (θ p q a x : ℝ) :
    row (bandArc θ p) (bandArc θ q) (farArc θ a) x =
      row (arc p p) (arc q q) (arc a (endpoint p q a)) (x+(p-θ)/2) := by
  unfold row
  rw [← phase_shift (section_profile (arc_profile p p) (arc_profile q q)
          (arc_profile a (endpoint p q a)) (x+(p-θ)/2))
        (section_periodic _ (arc_periodic q q) (arc_periodic _ _) _) ((q-θ)/2)]
  apply intervalIntegral.integral_congr
  intro y _
  dsimp only [bandArc, farArc, arc, endpoint]
  rw [show p-(x+(p-θ)/2) = (θ+p)/2-x by ring,
      show q-(y+(q-θ)/2) = (θ+q)/2-y by ring,
      show (p+q+a-1)/2-(x+(p-θ)/2+(y+(q-θ)/2)) = θ+(a-1)/2-(x+y) by ring]

theorem phase_cost (θ : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (ha : a ∈ Icc (0 : ℝ) 1) :
    (∫ x in (0 : ℝ)..1, row (bandArc θ p) (bandArc θ q) (farArc θ a) x) = arcCost p q a := by
  simp_rw [phase_row]
  rw [phase_shift (row_profile (arc_profile p p) (arc_profile q q)
        (arc_profile a (endpoint p q a))) (row_periodic (arc_periodic p p) _ (arc_periodic _ _))]
  exact unit_integral hp hq ha

end LocalPollard.ArcReal
