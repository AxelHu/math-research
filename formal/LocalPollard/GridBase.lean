import TerminalDensity.LocalAdd.Partition

/-! Cutting and selecting half-open cells of a uniform mesh. -/

open MeasureTheory Set
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard

variable {P F : ℝ → ℝ} {s : Finset ℕ} {i n : ℕ} {h cap : ℝ}

private def cell (h : ℝ) (i : ℕ) : Set ℝ := Ioc (i*h) (i*h+h)

private def gridWeight (P : ℝ → ℝ) (s : Finset ℕ) (h : ℝ) (w : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ i ∈ s, (cell h i).indicator (fun z => w i * P z) x

/-- Keep exactly the selected mesh intervals. -/
def gridMask (P : ℝ → ℝ) (s : Finset ℕ) (h : ℝ) : ℝ → ℝ :=
  gridWeight P s h (fun _ => 1)

private def clipWeight (P : ℝ → ℝ) (h cap : ℝ) (i : ℕ) : ℝ :=
  min (block P (i*h) h) (cap*h) / block P (i*h) h

/-- Attenuate the density separately on each mesh interval. The convention
for division by zero assigns zero weight to a cell of mass zero. -/
def gridClip (P : ℝ → ℝ) (n : ℕ) (h cap : ℝ) : ℝ → ℝ :=
  gridWeight P (Finset.range n) h (clipWeight P h cap)

private theorem disjoint_cells (hh : 0 < h) {x : ℝ} {i j : ℕ}
    (hi : x ∈ cell h i) (hij : i ≠ j) : x ∉ cell h j := by
  intro hj
  have before {k l : ℕ} (hkl : k < l) : k*h+h ≤ l*h := by
    have hk : (k : ℝ) + 1 ≤ l := by exact_mod_cast Nat.succ_le_of_lt hkl
    simpa only [add_mul, one_mul] using mul_le_mul_of_nonneg_right hk hh.le
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hj.1.not_ge (hi.2.trans (before hlt))
  · exact hi.1.not_ge (hj.2.trans (before hgt))

private theorem gridWeight_mem (P : ℝ → ℝ) (w : ℕ → ℝ) (hh : 0 < h)
    (hi : i ∈ s) {x : ℝ} (hx : x ∈ cell h i) :
    gridWeight P s h w x = w i * P x := by
  unfold gridWeight
  rw [Finset.sum_eq_single_of_mem i hi, indicator_of_mem hx]
  intro j _ hji
  exact indicator_of_notMem (disjoint_cells hh hx hji.symm) _

private theorem gridWeight_spec (hp : Profile P) (hh : 0 < h) (s : Finset ℕ)
    {w : ℕ → ℝ} (hw : ∀ i, w i ∈ Icc (0 : ℝ) 1) :
    Profile (gridWeight P s h w) ∧ ∀ x, gridWeight P s h w x ≤ P x := by
  have hb (x : ℝ) : gridWeight P s h w x ∈ Icc (0 : ℝ) (P x) := by
    by_cases hx : ∃ i ∈ s, x ∈ cell h i
    · obtain ⟨i, hi, hxi⟩ := hx
      rw [gridWeight_mem P w hh hi hxi]
      exact ⟨mul_nonneg (hw i).1 (hp.nn x), mul_le_of_le_one_left (hp.nn x) (hw i).2⟩
    · have hn : gridWeight P s h w x = 0 :=
        Finset.sum_eq_zero fun i hi => indicator_of_notMem (fun hxi => hx ⟨i, hi, hxi⟩) _
      rw [hn]
      exact ⟨le_rfl, hp.nn x⟩
  refine ⟨⟨?_, fun x => (hb x).1, fun x => (hb x).2.trans (hp.top x)⟩, fun x => (hb x).2⟩
  unfold gridWeight
  exact Finset.measurable_fun_sum _ fun _ _ =>
    (measurable_const.mul hp.meas).indicator measurableSet_Ioc

private theorem clipWeight_mem (hp : Profile P) (hh : 0 < h) (hc : 0 ≤ cap) (i : ℕ) :
    clipWeight P h cap i ∈ Icc (0 : ℝ) 1 := by
  have hb : 0 ≤ block P (i*h) h :=
    intervalIntegral.integral_nonneg (le_add_of_nonneg_right hh.le) (fun x _ => hp.nn x)
  unfold clipWeight
  refine ⟨div_nonneg (le_min hb (mul_nonneg hc hh.le)) hb, ?_⟩
  rcases hb.eq_or_lt with he | ht
  · rw [← he, div_zero]
    exact zero_le_one
  exact (div_le_one ht).mpr (min_le_left _ _)

theorem gridClip_profile (hp : Profile P) (hh : 0 < h) (hc : 0 ≤ cap) (n : ℕ) :
    Profile (gridClip P n h cap) :=
  (gridWeight_spec hp hh (Finset.range n) (clipWeight_mem hp hh hc)).1

theorem gridClip_le (hp : Profile P) (hh : 0 < h) (hc : 0 ≤ cap) (n : ℕ) (x : ℝ) :
    gridClip P n h cap x ≤ P x :=
  (gridWeight_spec hp hh (Finset.range n) (clipWeight_mem hp hh hc)).2 x

theorem gridClip_band (hp : Band P) (hh : 0 < h) (hc : 0 ≤ cap) (n : ℕ) :
    Band (gridClip P n h cap) :=
  ⟨gridClip_profile hp.toProfile hh hc n, fun x hx =>
    le_antisymm ((gridClip_le hp.toProfile hh hc n x).trans_eq (hp.out x hx))
      ((gridClip_profile hp.toProfile hh hc n).nn x)⟩

theorem gridMask_profile (hp : Profile P) (hh : 0 < h) (s : Finset ℕ) :
    Profile (gridMask P s h) :=
  (gridWeight_spec hp hh s (w := fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)).1

theorem gridMask_le (hp : Profile P) (hh : 0 < h) (s : Finset ℕ) (x : ℝ) :
    gridMask P s h x ≤ P x :=
  (gridWeight_spec hp hh s (w := fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)).2 x

theorem gridMask_band (hp : Band P) (hh : 0 < h) (s : Finset ℕ) :
    Band (gridMask P s h) :=
  ⟨gridMask_profile hp.toProfile hh s, fun x hx =>
    le_antisymm ((gridMask_le hp.toProfile hh s x).trans_eq (hp.out x hx))
      ((gridMask_profile hp.toProfile hh s).nn x)⟩

theorem gridClip_block (hp : Profile P) (hh : 0 < h) (hc : 0 ≤ cap) (hi : i < n) :
    block (gridClip P n h cap) (i*h) h = min (block P (i*h) h) (cap*h) := by
  have hs : i ∈ Finset.range n := Finset.mem_range.mpr hi
  have he : block (gridClip P n h cap) (i*h) h =
      clipWeight P h cap i * block P (i*h) h := by
    unfold block
    rw [← intervalIntegral.integral_const_mul]
    simp only [intervalIntegral.integral_of_le (le_add_of_nonneg_right hh.le)]
    exact setIntegral_congr_fun measurableSet_Ioc (fun {_} hx =>
      gridWeight_mem P (clipWeight P h cap) hh hs hx)
  rw [he, clipWeight]
  have hb : 0 ≤ block P (i*h) h :=
    intervalIntegral.integral_nonneg (le_add_of_nonneg_right hh.le) (fun x _ => hp.nn x)
  rcases hb.eq_or_lt with heq | hlt
  · rw [← heq, mul_zero, min_eq_left (mul_nonneg hc hh.le)]
  exact div_mul_cancel₀ _ hlt.ne'

theorem gridClip_block_le (hp : Profile P) (hh : 0 < h) (hc : 0 ≤ cap) (n i : ℕ) :
    block (gridClip P n h cap) (i*h) h ≤ cap*h := by
  by_cases hi : i < n
  · rw [gridClip_block hp hh hc hi]
    exact min_le_right _ _
  have he : block (gridClip P n h cap) (i*h) h = 0 := by
    unfold block
    rw [intervalIntegral.integral_of_le (le_add_of_nonneg_right hh.le)]
    calc
      _ = ∫ _x in Ioc (i*h) (i*h+h), (0 : ℝ) := by
        apply setIntegral_congr_fun measurableSet_Ioc
        intro x hx
        exact Finset.sum_eq_zero fun j hj =>
          indicator_of_notMem (disjoint_cells hh (i := i) hx
            (fun hji => hi (hji.symm ▸ Finset.mem_range.mp hj))) _
      _ = 0 := integral_zero _ _
  exact he.le.trans (mul_nonneg hc hh.le)

theorem gridClip_nonpos (P : ℝ → ℝ) (hh : 0 < h) (cap : ℝ) (n : ℕ)
    {x : ℝ} (hx : x ≤ 0) : gridClip P n h cap x = 0 := by
  unfold gridClip gridWeight
  apply Finset.sum_eq_zero
  intro i _
  have hn : x ∉ cell h i := fun hi => hi.1.not_ge (hx.trans (mul_nonneg (Nat.cast_nonneg i) hh.le))
  exact indicator_of_notMem hn _

theorem gridMask_block (P : ℝ → ℝ) (hh : 0 < h) (hi : i ∈ s) :
    block (gridMask P s h) (i*h) h = block P (i*h) h := by
  unfold block
  simp only [intervalIntegral.integral_of_le (le_add_of_nonneg_right hh.le)]
  refine setIntegral_congr_fun measurableSet_Ioc ?_
  intro x hx
  exact (gridWeight_mem P (fun _ => 1) hh hi hx).trans (one_mul _)

theorem gridMask_mass (hp : Profile P) (hh : 0 < h) (s : Finset ℕ) :
    mass (gridMask P s h) = ∑ i ∈ s, block P (i*h) h := by
  have hi (i : ℕ) : Integrable ((cell h i).indicator P) :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (hp.ii (i*h) (i*h+h)).1
  simp only [mass, gridMask, gridWeight, one_mul]
  rw [integral_finset_sum s (fun i _ => hi i)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_indicator (show MeasurableSet (cell h i) from measurableSet_Ioc), block,
    intervalIntegral.integral_of_le (le_add_of_nonneg_right hh.le)]
  rfl

theorem gridMask_mul (hp : Profile P) (hF : Profile F) (hh : 0 < h) (s : Finset ℕ) :
    mass (fun x => gridMask P s h x * F x) =
      ∑ i ∈ s, block (fun x => P x * F x) (i*h) h := by
  have hpF : Profile (fun x => P x * F x) :=
    ⟨hp.meas.mul hF.meas, fun x => mul_nonneg (hp.nn x) (hF.nn x),
      fun x => (mul_le_of_le_one_right (hp.nn x) (hF.top x)).trans (hp.top x)⟩
  rw [← gridMask_mass hpF hh s]
  congr 1
  ext x
  simp only [gridMask, gridWeight, one_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hx : x ∈ cell h i
  · rw [indicator_of_mem hx, indicator_of_mem hx]
  rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]

end LocalPollard
