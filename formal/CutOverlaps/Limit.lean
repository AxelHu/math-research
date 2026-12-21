import CutOverlaps.TreeTotal

/-! Normalizing the finite bound along an arbitrary diverging
schedule. The limit depends on the alphabet and the common
endpoint budget, not on the number of refinement levels. -/

noncomputable section
open Filter Topology
namespace CutOverlaps

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ} {g : ι → ℝ}

def factor (m : ℕ) := 2 + 3 * (Real.log m / Real.log 2)

theorem allowance_limit (m : ℕ) (a : ℝ) (hn : Tendsto n l atTop)
    (hg : Tendsto g l (𝓝 0)) :
    Tendsto (fun i => allowance m (n i) a (g i) / (n i:ℝ)) l (𝓝 (factor m * (4*a))) := by
  have one : Tendsto (fun i => (1/4:ℝ)^(n i)) l (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hn
  have two : Tendsto (fun i => (1/2:ℝ)^(n i)) l (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp hn
  have nz : Tendsto (fun i => ((n i:ℝ))⁻¹) l (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hn)
  have x := (tendsto_const_nhds (x := factor m)).mul
    (((tendsto_const_nhds (x := 4*a)).add hg).add ((tendsto_const_nhds (x := (7/3:ℝ))).mul one))
  have y := ((tendsto_const_nhds (x := 2*(2 / Real.log 2))).mul two).mul nz
  have z := x.add y
  simp only [mul_zero,add_zero] at z
  refine z.congr' ?_
  filter_upwards [hn.eventually (eventually_ge_atTop 1)] with i hi
  have h : (n i:ℝ) ≠ 0 := by exact_mod_cast (show n i ≠ 0 by omega)
  unfold allowance limitBits factor
  field_simp

theorem vanishing_budget (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ η : ℝ, 0 < η ∧ factor m * (4 * Real.sqrt η) < δ := by
  have z : ContinuousAt (fun t => factor m * (4 * Real.sqrt t)) (0:ℝ) := by fun_prop
  have e := z.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have ev := e.eventually (gt_mem_nhds (show factor m * (4 * Real.sqrt 0) < δ by simpa using hδ))
  exact ((show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin).and ev).exists

end CutOverlaps
