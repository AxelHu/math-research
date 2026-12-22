import EntropySubgroups.Circle.Decoder

/-!
# Saturation at high resolution

Each atom is tested against an exponential of minus the distance to it.
The two limits are separate. First select a continuous test distinguishing
this atom from the other atoms. Then send the observation noise to zero.
-/

noncomputable section

open Finset MeasureTheory ProbabilityTheory Real
open EntropyIncrements.Gauss
namespace EntropySubgroups.Circle
open Heat

open Filter Topology

def probe (z : Torus) (m r x : ℝ) : ℝ :=
  exp (-(r * ‖(x : Torus) - z‖)) / m

theorem probe_continuous (z : Torus) (m r : ℝ) : Continuous (probe z m r) := by
  have h : Continuous (fun x : ℝ => (x : Torus)) := AddCircle.continuous_mk' _
  unfold probe
  fun_prop

theorem probe_periodic (z : Torus) (m r : ℝ) : Function.Periodic (probe z m r) 1 := by
  intro x
  simp only [probe, AddCircle.coe_add, AddCircle.coe_period, add_zero]

theorem probe_limit (z : Torus) (m x : ℝ) :
    Tendsto (fun r => probe z m r x) atTop (𝓝 (if (x : Torus) = z then 1/m else 0)) := by
  classical
  split_ifs with hx
  · simp [probe, hx]
  · have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    have ha := tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.atTop_mul_const hn)
    simpa only [probe, Function.comp_apply, id_eq, zero_div] using ha.div_const m

variable {Ω : Type*} [Fintype Ω]

theorem select_probe (w Y : Ω → ℝ) (hw : ∀ i, 0 < w i) (i : Ω)
    (Z : Ω → Torus) (he : ∀ j, (Y j : Torus) = Z j) {ε : ℝ} (hε : 0 < ε) :
    ∃ F : ℝ → ℝ, Continuous F ∧ Function.Periodic F 1 ∧ (∀ x, 0 < F x) ∧
      -log (discreteAtom w Z i) - ε < log (F (Y i)) + 1 - ∑ j, w j * F (Y j) := by
  classical
  let m := discreteAtom w Z i
  have hm : 0 < m := sum_pos' (fun j _ => by split <;> simp [(hw j).le])
    ⟨i, mem_univ _, by simpa using hw i⟩
  have hh : Tendsto (fun r => ∑ j, w j * probe (Z i) m r (Y j)) atTop (𝓝 1) := by
    have h := tendsto_finset_sum (f := fun j r => w j * probe (Z i) m r (Y j))
      (a := fun j => w j * (if (Y j:Torus) = Z i then 1/m else 0))
      univ (fun j _ => (probe_limit (Z i) m (Y j)).const_mul _)
    have hs : (∑ j, w j * (if (Y j:Torus) = Z i then 1/m else 0)) = 1 := by
      calc
        _ = (∑ j, if Z j = Z i then w j else 0) / m := by
          rw [sum_div]
          refine sum_congr rfl fun j _ => ?_
          rw [he j]
          split <;> simp [div_eq_mul_inv]
        _ = m / m := by
          unfold m discreteAtom
          congr 1
          exact sum_congr rfl fun j _ => by split_ifs <;> rfl
        _ = 1 := div_self hm.ne'
    rwa [hs] at h
  obtain ⟨r,hr⟩ := (hh.eventually (gt_mem_nhds (show (1:ℝ) < 1+ε by linarith))).exists
  refine ⟨probe (Z i) m r, probe_continuous _ _ _, probe_periodic _ _ _,
    fun _ => div_pos (exp_pos _) hm, ?_⟩
  have heq : probe (Z i) m r (Y i) = m⁻¹ := by simp [probe, he i]
  rw [heq, log_inv]
  change -log m - ε < _
  linarith only [hr]

theorem saturation (w Y : Ω → ℝ) (hw : ∀ i, 0 < w i) (hs : ∑ i, w i = 1)
    (Z : Ω → Torus) (he : ∀ j, (Y j : Torus) = Z j) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop, discreteEntropy w Z - ε ≤ h w Y t - noiseH t := by
  have hi (i : Ω) : ∀ᶠ t in atTop, -log (discreteAtom w Z i) - ε ≤
      -noiseH t - eval t (Y i) (fun x => log (p w Y t x)) := by
    obtain ⟨F, hc, hp, hf, ht⟩ := select_probe w Y hw i Z he hε
    exact eventual_decoder w Y hw hs hc hp hf (Y i) ht
  filter_upwards [eventually_all.mpr hi] with t ht
  have h₀ := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (ht i) (hw i).le
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hs, one_mul, log_mixture w Y hw hs] at h₀
  unfold discreteEntropy
  linarith only [h₀]

end EntropySubgroups.Circle
