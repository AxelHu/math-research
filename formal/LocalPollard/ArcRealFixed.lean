import LocalPollard.ArcRealScores

/-! A genuine reciprocal-mesh sequence with both input masses fixed at
5/8 and the optimal sliding-window threshold fixed at 1/4. -/

open Set Filter
open scoped Topology
noncomputable section

open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard.ArcReal

open PeriodicScore

variable {n : ℕ} {θ : ℝ}

def mesh (θ : ℝ) (n : ℕ) : ℝ := 1/((n : ℝ)+θ)

theorem mesh_scale (hθ : 0 ≤ θ) (hn : 0 < n) : ((n : ℝ)+θ) * mesh θ n = 1 := by
  have hd : 0 < (n : ℝ)+θ := by positivity
  exact mul_one_div_cancel hd.ne'

theorem mesh_mem (hθ : 0 ≤ θ) (hn : 0 < n) : mesh θ n ∈ Ioc (0 : ℝ) 1 := by
  have hd : 0 < (n : ℝ)+θ := by positivity
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  exact ⟨one_div_pos.mpr hd, (div_le_iff₀ hd).mpr (by linarith only [hn',hθ])⟩

theorem mesh_limit (θ : ℝ) : Tendsto (mesh θ) atTop (𝓝[>] 0) := by
  unfold mesh
  simpa only [one_div, Function.comp_def] using
    (tendsto_inv_atTop_nhdsGT_zero.comp (tendsto_atTop_add_const_right atTop θ
      (tendsto_natCast_atTop_atTop (R := ℝ))))

theorem reciprocal_scale (hn : 0 < n) : (n : ℝ)*mesh 0 n = 1 := by
  simpa only [add_zero] using mesh_scale (θ := 0) le_rfl hn

def fixedInput (n : ℕ) : ℝ → ℝ := pulses (3/8) (fixedB (mesh 0 n)) (n+3/8)
def fixedTest (n : ℕ) : ℝ → ℝ := target (3/8) (fixedA (mesh 0 n)) (n+3/8)
def fixedSeq (n : ℕ) : ℝ := ratio (fixedInput n) (fixedInput n) (fixedTest n) (mesh 0 n) (1/4)

theorem fixed_witness (hn : 0 < n) :
    let h := mesh 0 n
    Band (fixedInput n) ∧ Profile (fixedTest n) ∧
    Function.Periodic (fixedTest n) (shortPeriod (3/8) h) ∧ mass (fixedInput n) = 5/8 ∧
    Tested (fixedTest n) h (1/4) ∧
    triple (fixedInput n) (fixedInput n) (fixedTest n) = fixedCost h := by
  let h := mesh 0 n
  have hh : h ∈ Ioc (0 : ℝ) 1 := mesh_mem le_rfl hn
  have hc : h ∈ Icc (0 : ℝ) 1 := ⟨hh.1.le,hh.2⟩
  have ht : (3/8 : ℝ) ∈ Icc 0 1 := by norm_num [mem_Icc]
  obtain ⟨hm,hw,hj⟩ := fixed_in_model hc
  obtain ⟨hb,ha⟩ := fixed_admissible hc
  have hp : fixedB h ∈ Icc (0 : ℝ) 1 := ⟨ht.1.trans hb.1,hb.2⟩
  have hu : fixedA h ∈ Icc (0 : ℝ) 1 := ⟨ha.1,by linarith only [ha.2,hh.1]⟩
  have hs := reciprocal_scale hn
  have hr := short_scale ht hh.1 hs
  exact ⟨pulses_band _ _ _, target_profile _ _ _, target_periodic _ _ hr,
    (pulses_mass ht hp (n := n) rfl hr).trans hm,
    (short_tested ht hu hh hs _).mpr hw.ge,
    (pulses_triple ht hp hp hu (n := n) rfl hr).trans hj⟩

theorem fixedSeq_eq (hn : 0 < n) : fixedSeq n = normalizedGap (mesh 0 n) := by
  obtain ⟨_,_,_,hm,_,hj⟩ := fixed_witness hn
  rw [fixedSeq, ratio, hm, hj]
  rfl

theorem fixed_loss (hn : 0 < n) :
    let h := mesh 0 n
    let J := triple (fixedInput n) (fixedInput n) (fixedTest n)
    sharpCost (5/8) (5/8) (1/4) - J = fixedQuartic h/(1+3*h/8)^2 ∧
    581/15488*h ≤ sharpCost (5/8) (5/8) (1/4) - J ∧
    sharpCost (5/8) (5/8) (1/4) - J ≤ h/16 := by
  have hh := mesh_mem (θ := 0) le_rfl hn
  have hc : mesh 0 n ∈ Icc (0 : ℝ) 1 := ⟨hh.1.le,hh.2⟩
  obtain ⟨_,_,_,_,_,hj⟩ := fixed_witness hn
  dsimp only
  rw [hj]
  exact ⟨fixed_gap hc,fixed_gap_bounds hc⟩

theorem fixedSeq_limit : Tendsto fixedSeq atTop (𝓝 (1/16)) := by
  refine (fixed_limit.comp (mesh_limit 0)).congr' ?_
  exact (eventually_gt_atTop (0 : ℕ)).mono fun _ hn => (fixedSeq_eq hn).symm

theorem fixedSeq_limsup : limsup fixedSeq atTop = 1/16 := fixedSeq_limit.limsup_eq

end LocalPollard.ArcReal
