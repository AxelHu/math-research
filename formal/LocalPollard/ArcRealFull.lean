import LocalPollard.ArcRealFixed

/-! The second real-line sequence has period h=1/(n+θ). Its leading
coefficient is uniform even if θ varies with n. The peak is obtained
by one fixed phase; no choice of subsequence or abstract maximizer enters. -/

open Set Filter
open scoped Topology
noncomputable section

open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard.ArcReal

open PeriodicScore

variable {n : ℕ} {θ : ℝ}

def fullInput (θ : ℝ) (n : ℕ) : ℝ → ℝ := pulses θ (1-periodPoint θ) (n+θ)
def fullTest (θ : ℝ) (n : ℕ) : ℝ → ℝ := target θ (1-2*periodPoint θ) (n+θ)
def fullSeq (θ : ℝ) (n : ℕ) : ℝ :=
  ratio (fullInput θ n) (fullInput θ n) (fullTest θ n) (mesh θ n) (1-2*periodPoint θ)

private theorem point_mem (hθ : θ ∈ Icc (0 : ℝ) 1) :
    1-periodPoint θ ∈ Icc (0 : ℝ) 1 ∧ 1-2*periodPoint θ ∈ Icc (0 : ℝ) 1 := by
  have hx := periodPoint_mem hθ
  exact ⟨⟨by linarith only [hx.2], by linarith only [hx.1]⟩,
    ⟨by linarith only [hx.2], by linarith only [hx.1]⟩⟩

theorem full_witness (hθ : θ ∈ Icc (0 : ℝ) 1) (hn : 0 < n) :
    let h := mesh θ n
    let x := periodPoint θ
    Band (fullInput θ n) ∧ Profile (fullTest θ n) ∧ Function.Periodic (fullTest θ n) h ∧
    1-2*x ∈ Icc (0 : ℝ) 1 ∧ Tested (fullTest θ n) h (1-2*x) ∧
    mass (fullInput θ n) = foldedMass θ h (1-x) ∧
    triple (fullInput θ n) (fullInput θ n) (fullTest θ n) = layerCost θ h (1-x) (1-x) (1-2*x) := by
  have hr := mesh_scale hθ.1 hn
  obtain ⟨hp,ha⟩ := point_mem hθ
  exact ⟨pulses_band _ _ _, target_profile _ _ _, target_periodic _ _ hr, ha,
    (exact_tested ha (mesh_mem hθ.1 hn) hr θ _).mpr le_rfl,
    pulses_mass hθ hp (n := n) rfl hr, pulses_triple hθ hp hp ha (n := n) rfl hr⟩

theorem fullSeq_eq (hθ : θ ∈ Icc (0 : ℝ) 1) (hn : 0 < n) :
    let x := periodPoint θ
    fullSeq θ n = exactRatio θ (mesh θ n) (1-x) (1-x) (1-2*x) := by
  obtain ⟨hp,ha⟩ := point_mem hθ
  exact ratio_eq hθ hp hp ha (n := n) rfl (mesh_scale hθ.1 hn) _ _

theorem fullSeq_bounds (hθ : θ ∈ Icc (0 : ℝ) 1) (hn : 0 < n) :
    fullSeq θ n ∈ Icc (periodValue θ - 3*mesh θ n/2) (periodValue θ + 5*mesh θ n/4) := by
  have hh := mesh_mem hθ.1 hn
  obtain ⟨hp,ha⟩ := point_mem hθ
  rw [fullSeq_eq hθ hn]
  exact ⟨exactRatio_witness hθ hh,exactRatio_le hθ hh hp hp ha⟩

theorem fullSeq_uniform {s : ℕ → ℝ} (hs : ∀ᶠ n in atTop, s n ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun n => fullSeq (s n) n - periodValue (s n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hm := (mesh_limit 0).mono_right nhdsWithin_le_nhds
  filter_upwards [hs, eventually_gt_atTop (0 : ℕ),
    hm.eventually (gt_mem_nhds (show (0 : ℝ) < ε/2 by positivity))] with n hθ hn h
  have hu : mesh (s n) n ≤ mesh 0 n := by
    unfold mesh
    apply one_div_le_one_div_of_le (by positivity)
    exact add_le_add_right hθ.1 _
  obtain ⟨hl,hr⟩ := fullSeq_bounds hθ hn
  change mesh 0 n < ε/2 at h
  rw [Real.dist_eq, sub_zero]
  exact abs_lt.mpr ⟨by linarith only [hl,hu,h,hε],by linarith only [hr,hu,h,hε]⟩

theorem fullSeq_limit (hθ : θ ∈ Icc (0 : ℝ) 1) :
    Tendsto (fullSeq θ) atTop (𝓝 (periodValue θ)) := by
  have he := fullSeq_uniform (s := fun _ => θ) (Eventually.of_forall fun _ => hθ)
  simpa only [sub_add_cancel, zero_add] using he.add_const (periodValue θ)

theorem peak_limit : Tendsto (fullSeq periodTheta) atTop (𝓝 periodPeak) := by
  rw [← periodValue_at_peak]
  exact fullSeq_limit periodTheta_mem

theorem peak_limsup : limsup (fullSeq periodTheta) atTop = periodPeak :=
  peak_limit.limsup_eq

end LocalPollard.ArcReal
