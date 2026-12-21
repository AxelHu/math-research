import LocalPollard.ShearBase

/-! The overlap with the complement controls the cost of a translated thin test. -/

open MeasureTheory Set
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard

variable {P Q T : ℝ → ℝ} {a h x y : ℝ} {n : ℕ}

/-- The inverse image of one mesh cell is either inside the unit interval,
or disjoint from the support of the first input. -/
theorem shear_cell (hp : Band P) (hq : Band Q) (hr : Profile T)
    (hh : 0 < h) (hin : ∀ z ∉ Icc h (1-h), P z = 0)
    (ha : 0 < a) (ht : Tested T h a) (hx : x ∈ Icc (0 : ℝ) 1) (n i : ℕ) (y : ℝ) :
    block (fibre P (gridClip T (2*n) h a) y) (i*h-y) h ≤
      block (fibre Q T x) (i*h-y) h +
      block P (i*h-y) h * block (opposite Q) (i*h-y) h / (a*h) := by
  let u := (i : ℝ)*h-y
  have hu : u ≤ u+h := le_add_of_nonneg_right hh.le
  have hpn : 0 ≤ block P u h :=
    intervalIntegral.integral_nonneg hu (fun z _ => hp.nn z)
  have hwn : 0 ≤ block (opposite Q) u h :=
    intervalIntegral.integral_nonneg hu (fun z _ => (opposite_band hq).nn z)
  have hcn : 0 ≤ block (fibre Q T x) u h :=
    intervalIntegral.integral_nonneg hu (fun z _ => (fibre_band hq hr x).nn z)
  have hg := gridClip_profile hr hh ha.le (2*n)
  have hf := fibre_band hp hg y
  have hd : block (fibre P (gridClip T (2*n) h a) y) u h ≤ block P u h :=
    intervalIntegral.integral_mono_on hu (hf.ii _ _) (hp.ii _ _)
      (fun z _ => mul_le_of_le_one_right (hp.nn z) (hg.top _))
  by_cases hv : 0 ≤ u ∧ u+h ≤ 1
  · refine shear_arith hpn hwn (mul_pos ha hh) hcn ?_ hd ?_
    · rw [opposite_block hq hh hv.1 hv.2]
      linarith only [fibre_cell hq hr hh ht hv.1 hv.2 hx]
    · have hshift := hg.comp (g := fun z => y+z) (measurable_const.add measurable_id)
      calc
        _ ≤ ∫ z in u..u+h, gridClip T (2*n) h a (y+z) :=
          intervalIntegral.integral_mono_on hu (hf.ii _ _) (hshift.ii _ _)
            (fun z _ => mul_le_of_le_one_left (hg.nn _) (hp.top z))
        _ = block (gridClip T (2*n) h a) (i*h) h := by
          rw [intervalIntegral.integral_comp_add_left, ← add_assoc,
            show y + u = i*h by unfold u; ring]
          rfl
        _ ≤ _ := gridClip_block_le hr hh ha.le (2*n) i
  · have hz : block P u h = 0 := by
      calc
        _ = ∫ _z in u..u+h, (0 : ℝ) := by
          apply intervalIntegral.integral_congr
          rw [uIcc_of_le hu]
          intro z hz
          exact hin z fun hb => hv ⟨by linarith [hz.2, hb.1], by linarith [hz.1, hb.2]⟩
        _ = 0 := by simp
    exact (hd.trans_eq hz).trans
      (add_nonneg hcn (div_nonneg (mul_nonneg hpn hwn) (mul_pos ha hh).le))

/-- A translated thinned row is bounded by the original cost and the average
overlap with the complementary band. No division by the mass of the input is needed. -/
theorem shear_bound (hp : Band P) (hq : Band Q) (hr : Profile T)
    (hh : 0 < h) (he : (n : ℝ)*h = 1) (hin : ∀ z ∉ Icc h (1-h), P z = 0)
    (ha : 0 < a) (ht : Tested T h a) (hy : y ∈ Icc (0 : ℝ) 1) :
    mass P * mass (fun x => P x * gridClip T (2*n) h a (x+y)) ≤
      triple P Q T + mass P * (∫ t in -h..h, cross P (opposite Q) t) / (a*h) := by
  let F := fibre P (gridClip T (2*n) h a) y
  let e := ∫ t in -h..h, cross P (opposite Q) t
  have hf := fibre_band hp (gridClip_profile hr hh ha.le (2*n)) y
  have hb : mass P * (mass F - e/(a*h)) ≤ triple P Q T := by
    refine cost_ge hp hq hr _ fun x hx => ?_
    have hc := fibre_band hq hr x
    rw [sub_le_iff_le_add, ← shear_sum hf.int hf.out he hy, ← shear_sum hc.int hc.out he hy]
    have hs := Finset.sum_le_sum (s := Finset.range (2*n)) (fun i _ =>
      shear_cell hp hq hr hh hin ha ht hx n i y)
    rw [Finset.sum_add_distrib, ← Finset.sum_div] at hs
    exact hs.trans (add_le_add le_rfl (div_le_div_of_nonneg_right
      (shear_cross_le hp (opposite_band hq) hh he hy) (mul_pos ha hh).le))
  rw [mul_sub, ← mul_div_assoc, sub_le_iff_le_add] at hb
  have hF : F = fun x => P x * gridClip T (2*n) h a (x+y) := by
    funext z
    simp only [F, fibre, add_comm y]
  rw [hF] at hb
  exact hb

end LocalPollard
