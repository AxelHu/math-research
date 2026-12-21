import LocalPollard.PhaseFoldCircle

/-! The exact weighted folding formula for arbitrary real input profiles. -/

open MeasureTheory Set Topology
open Filter hiding join
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard.PhaseFold

open Arc PeriodicScore

variable {P Q T : ℝ → ℝ} {n : ℕ} {r θ : ℝ}

def cell (P : ℝ → ℝ) (r : ℝ) (i : ℕ) (t : ℝ) : ℝ := P (r * (i+t))

def bulk (P : ℝ → ℝ) (r : ℝ) (n : ℕ) (t : ℝ) : ℝ :=
  (∑ i ∈ Finset.range n, cell P r i t) / n

def extra (P : ℝ → ℝ) (r : ℝ) (n : ℕ) (θ : ℝ) : ℝ → ℝ :=
  {t | t ≤ θ}.indicator (cell P r n)

theorem one : Profile (fun _ => (1 : ℝ)) :=
  ⟨measurable_const, fun _ => zero_le_one, fun _ => le_rfl⟩

theorem product (hp : Profile P) (hq : Profile Q) : Profile (fun x => P x * Q x) :=
  ⟨hp.meas.mul hq.meas, fun x => mul_nonneg (hp.nn x) (hq.nn x),
    fun x => (mul_le_of_le_one_right (hp.nn x) (hq.top x)).trans (hp.top x)⟩

theorem cell_profile (hp : Profile P) (i : ℕ) : Profile (cell P r i) :=
  hp.comp (g := fun t => r * (i+t)) (measurable_const.mul (measurable_const.add measurable_id))

theorem bulk_profile (hp : Profile P) (hn : 0 < (n : ℝ)) : Profile (bulk P r n) where
  meas := by
    unfold bulk
    exact (Finset.measurable_sum _ (fun i _ => (cell_profile hp i).meas)).div_const _
  nn t := div_nonneg (Finset.sum_nonneg fun i _ => (cell_profile hp i).nn t) hn.le
  top t := by
    unfold bulk
    rw [div_le_iff₀ hn, one_mul]
    simpa using (Finset.sum_le_sum (s := Finset.range n)
      fun i _ => (cell_profile (r := r) hp i).top t)

theorem extra_profile (hp : Profile P) : Profile (extra P r n θ) where
  meas := (cell_profile (r := r) hp n).meas.indicator measurableSet_Iic
  nn _ := indicator_nonneg (fun t _ => (cell_profile hp n).nn t) _
  top t := by
    by_cases ht : t ∈ {t | t ≤ θ}
    · rw [extra, indicator_of_mem ht]
      exact (cell_profile hp n).top t
    rw [extra, indicator_of_notMem ht]
    exact zero_le_one

theorem mean_extra_le (hp : Profile P) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    mean (extra P r n θ) ≤ θ := by
  rw [mean, extra, intervalIntegral.integral_indicator hθ]
  have hc := cell_profile (r := r) hp n
  have h := intervalIntegral.integral_mono_on hθ.1 (hc.ii _ _)
    (intervalIntegrable_const (c := (1 : ℝ))) (fun t _ => hc.top t)
  simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] using h

theorem cell_measure (ft : Function.Periodic T r) (P : ℝ → ℝ) (i : ℕ) (x : ℝ) :
    (∫ t in (i : ℝ)..i+x, P (r*t)*T (r*t)) =
      ∫ t in (0 : ℝ)..x, cell P r i t * T (r*t) := by
  have hs := intervalIntegral.integral_comp_add_left
    (a := 0) (b := x) (fun t => P (r*t)*T (r*t)) (i : ℝ)
  rw [add_zero] at hs
  rw [← hs]
  apply intervalIntegral.integral_congr
  intro t _
  have hg : T (r*(i+t)) = T (r*t) := by
    rw [mul_add, mul_comm r (i : ℝ), add_comm]
    exact ft.nat_mul i _
  dsimp only [cell]
  rw [hg]

private theorem bulk_measure (hp : Profile P) (ht : Profile T) (ft : Function.Periodic T r)
    (n : ℕ) :
    (∫ t in (0 : ℝ)..n, P (r*t)*T (r*t)) =
      n * mean (fun t => bulk P r n t*T (r*t)) := by
  have hc := ht.comp (g := fun t => r*t) (measurable_const.mul measurable_id)
  have hi := (product hp ht).comp (g := fun t => r*t) (measurable_const.mul measurable_id)
  have hs := intervalIntegral.sum_integral_adjacent_intervals
    (a := fun i : ℕ => (i : ℝ)) (n := n) (f := fun t => P (r*t)*T (r*t))
    (μ := volume) (fun _ _ => hi.ii _ _)
  simp only [Nat.cast_succ, Nat.cast_zero, cell_measure ft] at hs
  rw [← hs, mean]
  unfold bulk
  simp_rw [div_mul_eq_mul_div, Finset.sum_mul]
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_finset_sum
      (f := fun i t => cell P r i t * T (r*t)) (fun i _ => (product (cell_profile hp i) hc).ii _ _)]
  by_cases hn : (n : ℝ) = 0
  · have hz : n = 0 := by exact_mod_cast hn
    simp [hz]
  exact (mul_div_cancel₀ _ hn).symm

theorem fold (hp : Profile P) (ht : Profile T) (ft : Function.Periodic T r)
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hr : (n+θ)*r = 1) :
    mean (fun x => P x * T x) =
      (1-θ*r) * mean (fun t => bulk P r n t * T (r*t)) +
      r * mean (fun t => extra P r n θ t * T (r*t)) := by
  have hi := (product hp ht).comp (g := fun t => r*t) (measurable_const.mul measurable_id)
  have hd := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := n+θ)
    (fun t => P t*T t) r
  rw [smul_eq_mul, mul_zero, mul_comm r (n+θ), hr] at hd
  have he : (∫ t in (n : ℝ)..n+θ, P (r*t)*T (r*t)) =
      mean (fun t => extra P r n θ t * T (r*t)) := by
    rw [cell_measure ft, mean, ← intervalIntegral.integral_indicator hθ]
    simp only [extra, indicator_mul_left]
  have hn : r*n = 1-θ*r := by rw [add_mul] at hr; linarith only [hr]
  unfold mean at *
  rw [← hd, ← intervalIntegral.integral_add_adjacent_intervals (hi.ii 0 n) (hi.ii n (n+θ)),
      he, mul_add, bulk_measure hp ht ft, ← mul_assoc, hn]
  rfl

end LocalPollard.PhaseFold
