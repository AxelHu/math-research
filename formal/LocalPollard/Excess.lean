import LocalPollard.Weighted

open MeasureTheory Set Topology
open Filter hiding join
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard

variable {P Q T : ℝ → ℝ} {h α d : ℝ} {n : ℕ}

/-- Cost as seen from a fixed point of the first factor. -/
def fibre (Q T : ℝ → ℝ) (x : ℝ) (y : ℝ) := Q y * T (x+y)

theorem fibre_band (hq : Band Q) (hr : Profile T) (x : ℝ) : Band (fibre Q T x) := by
  refine ⟨⟨hq.meas.mul (hr.meas.comp (measurable_const.add measurable_id)),
    fun y => mul_nonneg (hq.nn y) (hr.nn _), ?_⟩,?_⟩
  · exact fun y => (mul_le_of_le_one_right (hq.nn y) (hr.top _)).trans (hq.top y)
  intro y hy
  simp only [fibre, hq.out y hy, zero_mul]

theorem weighted_eq (P Q T : ℝ → ℝ) (x : ℝ) :
    weighted P Q T x = P x * mass (fibre Q T x) := by
  simp only [weighted, fibre, mass, mul_assoc, integral_const_mul]

theorem cost_ge (hp : Band P) (hq : Band Q) (hr : Profile T) (b : ℝ)
    (hb : ∀ x ∈ Icc (0 : ℝ) 1, b ≤ mass (fibre Q T x)) :
    mass P * b ≤ triple P Q T := by
  unfold mass
  rw [← integral_mul_const]
  refine integral_mono (hp.int.mul_const _) (weighted_band hp hq hr).int ?_
  intro x
  change P x * b ≤ weighted P Q T x
  rw [weighted_eq]
  by_cases hx : x ∈ Icc (0 : ℝ) 1
  · exact mul_le_mul_of_nonneg_left (hb x hx) (hp.nn x)
  rw [hp.out x hx, zero_mul, zero_mul]

theorem grid_pos {i : ℕ} (hh : 0 < h) (he : (n : ℝ)*h = 1)
    (hi : i < n) : 0 ≤ (i : ℝ)*h ∧ (i : ℝ)*h+h ≤ 1 := by
  have hi' : (i : ℝ)+1 ≤ (n : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt hi)
  exact ⟨by positivity,by linarith [mul_le_mul_of_nonneg_right hi' hh.le]⟩

theorem fibre_cell (hq : Band Q) (hr : Profile T) (hh : 0 < h)
    (ht : Tested T h α) {u x : ℝ} (hu : 0 ≤ u) (hv : u+h ≤ 1)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    block Q u h - (1-α)*h ≤ block (fibre Q T x) u h := by
  have hg := hr.comp (g := fun y => x+y) (measurable_const.add measurable_id)
  have hb := ht (x+u) (add_nonneg hx.1 hu) (by linarith [hx.2])
  have hi : (∫ y in u..u+h, Q y + T (x+y) - 1) ≤ block (fibre Q T x) u h :=
    intervalIntegral.integral_mono_on (by linarith : u ≤ u+h)
      (((hq.ii _ _).add (hg.ii _ _)).sub intervalIntegrable_const)
      ((fibre_band hq hr x).ii _ _) (fun y _ => by
        unfold fibre
        linarith only [mul_nonneg (sub_nonneg.mpr (hq.top y))
          (sub_nonneg.mpr (hr.top (x+y)))])
  rw [intervalIntegral.integral_sub ((hq.ii _ _).add (hg.ii _ _)) intervalIntegrable_const,
      intervalIntegral.integral_add (hq.ii _ _) (hg.ii _ _), intervalIntegral.integral_const,
      smul_eq_mul, intervalIntegral.integral_comp_add_left, ← add_assoc] at hi
  unfold block at *
  linarith only [hi,hb]

theorem cost_unit (hp : Band P) (hq : Band Q) (hr : Profile T)
    (hh : 0 < h) (he : (n : ℝ)*h = 1) (ht : Tested T h α) :
    mass P * (mass Q - (1-α)) ≤ triple P Q T := by
  refine cost_ge hp hq hr _ fun x hx => ?_
  have hb := fibre_cell hq hr zero_lt_one (ht.unit hr hh he)
    (u := 0) le_rfl (by norm_num) hx
  rw [hq.mass_eq, (fibre_band hq hr x).mass_eq]
  simpa only [block, zero_add, mul_one] using hb

/-- Total excess of the cell masses over their allowed density. -/
def excess (Q : ℝ → ℝ) (n : ℕ) (h d : ℝ) :=
  ∑ i ∈ Finset.range n, (block Q (i*h) h - min (block Q (i*h) h) (d*h))

theorem cost_excess (hp : Band P) (hq : Band Q) (hr : Profile T)
    (hh : 0 < h) (he : (n : ℝ)*h = 1) (ht : Tested T h α) :
    mass P * excess Q n h (1-α) ≤ triple P Q T := by
  refine cost_ge hp hq hr _ fun x hx => ?_
  have hf := fibre_band hq hr x
  rw [← block_sum hf.int hf.out he]
  apply Finset.sum_le_sum
  intro i hi
  obtain ⟨hu,hv⟩ := grid_pos hh he (Finset.mem_range.mp hi)
  rw [sub_le_iff_le_add, add_min]
  exact le_min (le_add_of_nonneg_left (intervalIntegral.integral_nonneg
    (by linarith : (i : ℝ)*h ≤ i*h+h) fun y _ => hf.nn y))
    (sub_le_iff_le_add.mp (fibre_cell hq hr hh ht hu hv hx))

theorem cost_le_of_le {P' Q' : ℝ → ℝ}
    (hp : Band P) (hq : Band Q) (hp' : Band P') (hq' : Band Q') (hr : Profile T)
    (hP : ∀ x, P' x ≤ P x) (hQ : ∀ y, Q' y ≤ Q y) :
    triple P' Q' T ≤ triple P Q T := by
  have ha := triple_int hp'.int hq'.int hr
  have hb := triple_int hp.int hq.int hr
  have ht := integral_mono ha hb (by
    intro z
    exact mul_le_mul_of_nonneg_right (mul_le_mul (hP _) (hQ _)
      (hq'.nn _) (hp.nn _)) (hr.nn _))
  rw [integral_prod _ ha, integral_prod _ hb] at ht
  exact ht

end LocalPollard
