import LocalPollard.Coupled

open MeasureTheory Set Topology
open Filter hiding join
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard

variable {P Q T : ℝ → ℝ} {h α d : ℝ} {n : ℕ}

def opposite (Q : ℝ → ℝ) : ℝ → ℝ := (Icc (0 : ℝ) 1).indicator (fun y => 1-Q y)

theorem opposite_band (hq : Band Q) : Band (opposite Q) := by
  refine ⟨⟨hq.om.meas.indicator measurableSet_Icc,
    indicator_nonneg fun y _ => hq.om.nn y, ?_⟩, fun _ hy => indicator_of_notMem hy _⟩
  intro y
  by_cases hy : y ∈ Icc (0 : ℝ) 1
  · rw [opposite, indicator_of_mem hy]
    exact hq.om.top y
  rw [opposite, indicator_of_notMem hy]
  exact zero_le_one

theorem opposite_sum (hq : Band Q) (x : ℝ) : Q x + opposite Q x ≤ 1 := by
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · rw [opposite, indicator_of_mem hx]
    exact le_of_eq (add_sub_cancel _ _)
  rw [opposite, indicator_of_notMem hx, add_zero]
  exact hq.top x

theorem opposite_block (hq : Band Q) (hh : 0 < h)
    {u : ℝ} (hu : 0 ≤ u) (hv : u+h ≤ 1) :
    block (opposite Q) u h = h - block Q u h := by
  have ha : u ≤ u+h := by linarith
  have he : block (opposite Q) u h = ∫ x in u..u+h, 1 - Q x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ha] at hx
    exact indicator_of_mem (show x ∈ Icc (0 : ℝ) 1 from
      ⟨hu.trans hx.1,hx.2.trans hv⟩) _
  rw [he, intervalIntegral.integral_sub intervalIntegrable_const (hq.ii _ _)]
  simp only [block, intervalIntegral.integral_const, smul_eq_mul, mul_one, add_sub_cancel_left]

theorem opposite_mass (hq : Band Q) : mass (opposite Q) = 1 - mass Q := by
  rw [(opposite_band hq).mass_eq, hq.mass_eq]
  simpa only [block, zero_add] using opposite_block hq zero_lt_one (u := 0) le_rfl (by norm_num)

theorem cross_opposite (hp : Band P) (hq : Band Q) (t : ℝ) :
    cross P Q t + cross P (opposite Q) t ≤ mass P := by
  have h₁ := Transform.band_meet hp hq t
  have h₂ := Transform.band_meet hp (opposite_band hq) t
  change mass (meet P Q t) + mass (meet P (opposite Q) t) ≤ mass P
  rw [mass, mass, ← integral_add h₁.int h₂.int]
  apply integral_mono (h₁.int.add h₂.int) hp.int
  intro x
  simp only [Pi.add_apply, meet, ← mul_add]
  exact mul_le_of_le_one_right (hp.nn x) (opposite_sum hq _)

theorem fibre_split (hq : Band Q) (hr : Profile T) (x : ℝ) :
    mass (fibre Q T x) + mass (fibre (opposite Q) T x) = block T x 1 := by
  have ha := fibre_band hq hr x
  have hb := fibre_band (opposite_band hq) hr x
  rw [ha.mass_eq, hb.mass_eq, ← intervalIntegral.integral_add (ha.ii _ _) (hb.ii _ _)]
  have he : (∫ y in (0 : ℝ)..1, T (x+y)) = block T x 1 := by
    rw [intervalIntegral.integral_comp_add_left, add_zero]
    rfl
  rw [← he]
  apply intervalIntegral.integral_congr
  intro y hy
  rw [uIcc_of_le zero_le_one] at hy
  simp only [fibre, opposite, indicator_of_mem hy]
  ring

theorem split_cost (hp : Band P) (hq : Band Q) (hr : Profile T) {b : ℝ}
    (hb : ∀ x ∈ Icc (0 : ℝ) 1, b ≤ block T x 1) :
    b * mass P ≤ triple P Q T + triple P (opposite Q) T := by
  have ha := weighted_band hp hq hr
  have hc := weighted_band hp (opposite_band hq) hr
  change b * mass P ≤ mass (weighted P Q T) + mass (weighted P (opposite Q) T)
  unfold mass
  rw [← integral_add ha.int hc.int, mul_comm b, ← integral_mul_const]
  refine integral_mono (hp.int.mul_const _) (ha.int.add hc.int) ?_
  intro x
  simp only [weighted_eq, ← mul_add, fibre_split hq hr]
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact mul_le_mul_of_nonneg_left (hb x hx) (hp.nn x)
  simp only [hp.out x hx, zero_mul, le_refl]

end LocalPollard
