import LocalPollard.GridWindow

/-! Cell identities for the selected part and for the loss under clipping. -/

open MeasureTheory Set
noncomputable section
open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard

variable {P T : ℝ → ℝ} {h cap : ℝ} {n : ℕ}

/-- A translation of the thinned profile costs at most two cell caps
for each selected input cell. The shift can have either sign. -/
theorem gridMask_shift_le (hp : Profile P) (hT : Profile T) (hh : 0 < h) (hc : 0 ≤ cap)
    (n : ℕ) (s : Finset ℕ) (u : ℝ) :
    mass (fun x => gridMask P s h x * gridClip T n h cap (x+u)) ≤
      (s.card : ℝ)*(2*cap*h) := by
  let F := fun x => gridClip T n h cap (x+u)
  have hf : Profile F := (gridClip_profile hT hh hc n).comp
    (g := fun x => x+u) (measurable_id.add measurable_const)
  have hpf : Profile (fun x => P x * F x) :=
    ⟨hp.meas.mul hf.meas, fun x => mul_nonneg (hp.nn x) (hf.nn x),
      fun x => (mul_le_of_le_one_right (hp.nn x) (hf.top x)).trans (hp.top x)⟩
  change mass (fun x => gridMask P s h x * F x) ≤ _
  rw [gridMask_mul hp hf hh s]
  have hle (i : ℕ) (_ : i ∈ s) : block (fun x => P x * F x) (i*h) h ≤ 2*cap*h := by
    calc
      _ ≤ block F (i*h) h :=
        intervalIntegral.integral_mono_on (le_add_of_nonneg_right hh.le)
          (hpf.ii _ _) (hf.ii _ _) (fun x _ => mul_le_of_le_one_left (hf.nn x) (hp.top x))
      _ = block (gridClip T n h cap) (i*h+u) h := by
        unfold block F
        rw [intervalIntegral.integral_comp_add_right, add_right_comm]
      _ ≤ _ := gridClip_h hT hh hc n _
  simpa only [Finset.sum_const, nsmul_eq_mul] using Finset.sum_le_sum hle

/-- The exact retained mass, with no assumption of pointwise constancy. -/
theorem gridClip_mass_cells (hp : Band P) (hh : 0 < h) (hc : 0 ≤ cap)
    (he : (n : ℝ)*h = 1) :
    mass (gridClip P n h cap) =
      ∑ i ∈ Finset.range n, min (block P (i*h) h) (cap*h) := by
  have hf := gridClip_band hp hh hc n
  rw [← block_sum hf.int hf.out he]
  exact Finset.sum_congr rfl fun i hi =>
    gridClip_block hp.toProfile hh hc (Finset.mem_range.mp hi)

/-- Only the part above each cell cap is discarded. -/
theorem gridClip_loss_cells (hp : Band P) (hh : 0 < h) (hc : 0 ≤ cap)
    (he : (n : ℝ)*h = 1) :
    mass P - mass (gridClip P n h cap) =
      ∑ i ∈ Finset.range n, max (block P (i*h) h - cap*h) 0 := by
  rw [gridClip_mass_cells hp hh hc he, ← block_sum hp.int hp.out he,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases le_total (block P (i*h) h) (cap*h) with hlo | hhi
  · rw [min_eq_left hlo, sub_self, max_eq_right (sub_nonpos.mpr hlo)]
  · rw [min_eq_right hhi, max_eq_left (sub_nonneg.mpr hhi)]

end LocalPollard
