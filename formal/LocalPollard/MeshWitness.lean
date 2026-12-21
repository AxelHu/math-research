import LocalPollard.MeshWitnessBenchmark
import LocalPollard.Dilate

/-! Real lower bounds for arbitrary phases. The supremum here allows all
measurable inputs and targets, without periodicity or equality of the inputs.
Only the coarse uniform bound from Dilate is needed to make it bounded. -/

open Set Filter
open scoped Topology
noncomputable section

open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard.MeshWitness

open ArcReal PeriodicScore

def feasible (h : ℝ) : Set ℝ :=
  {v | ∃ (P Q T : ℝ → ℝ) (a : ℝ), Band P ∧ Band Q ∧ Profile T ∧
    a ∈ Icc (0:ℝ) 1 ∧ Tested T h a ∧ ratio P Q T h a = v}

def optimum (h : ℝ) := sSup (feasible h)

variable {h η : ℝ}

theorem feasible_upper (hh : h ∈ Ioc (0:ℝ) 1) : 3 ∈ upperBounds (feasible h) := by
  rintro _ ⟨P,Q,T,a,hp,hq,ht,ha,hw,rfl⟩
  exact (div_le_iff₀ hh.1).mpr (by
    linarith only [pollard_any_uniform hp hq ht hh.1 hh.2 ha.1 ha.2 hw])

theorem benchmark_mem (hh : h ∈ Ioc (0:ℝ) 1) : benchmark h ∈ feasible h := by
  obtain ⟨hp,ht,hb,hw,_⟩ := (atWindow_witness hh).1
  exact ⟨_,_,_,_,hp,hp,ht,hb,hw,rfl⟩

theorem benchmark_le (hh : h ∈ Ioc (0:ℝ) 1) : benchmark h ≤ optimum h :=
  le_csSup ⟨3,feasible_upper hh⟩ (benchmark_mem hh)

theorem optimum_le (hh : h ∈ Ioc (0:ℝ) 1) : optimum h ≤ 3 :=
  csSup_le ⟨benchmark h,benchmark_mem hh⟩ (feasible_upper hh)

theorem optimum_lower (hh : h ∈ Ioc (0:ℝ) 1) :
    leading (Int.fract (1/h)) - 3*h/2 ≤ optimum h := by
  linarith only [(abs_le.mp (atWindow_witness hh).2).1,benchmark_le hh]

theorem optimum_mesh {n : ℕ} (hη : η ∈ Icc (0:ℝ) 1) (hn : 0 < n) :
    leading η - 3*mesh η n/2 ≤ optimum (mesh η n) := by
  obtain ⟨⟨hp,ht,hb,hw,_⟩,he⟩ := witness hη hn
  have hm : loss η n ∈ feasible (mesh η n) := ⟨_,_,_,_,hp,hp,ht,hb,hw,rfl⟩
  have hu : loss η n ≤ optimum (mesh η n) :=
    le_csSup ⟨3,feasible_upper (mesh_mem hη.1 hn)⟩ hm
  linarith only [(abs_le.mp he).1,hu]

theorem optimum_phase_liminf {s : ℕ → ℝ} (hs : ∀ᶠ n in atTop, s n ∈ Icc (0:ℝ) 1) :
    0 ≤ liminf (fun n => optimum (mesh (s n) n) - leading (s n)) atTop := by
  have he := loss_uniform hs
  have hu : IsBoundedUnder (· ≤ ·) atTop
      (fun n => optimum (mesh (s n) n) - leading (s n)) := by
    refine ⟨3-(Real.sqrt 2-1)/8,?_⟩
    change ∀ᶠ n in atTop, optimum (mesh (s n) n) - leading (s n) ≤ 3-(Real.sqrt 2-1)/8
    filter_upwards [hs,eventually_gt_atTop (0:ℕ)] with n hη hn
    exact sub_le_sub (optimum_le (mesh_mem hη.1 hn)) (leading_minimum.2 ⟨_,hη,rfl⟩)
  rw [← he.liminf_eq]
  apply liminf_le_liminf _ he.isBoundedUnder_ge hu.isCobounded_flip
  filter_upwards [hs,eventually_gt_atTop (0:ℕ)] with n hη hn
  obtain ⟨hp,ht,hb,hw,_⟩ := (witness hη hn).1
  have hm : loss (s n) n ∈ feasible (mesh (s n) n) := ⟨_,_,_,_,hp,hp,ht,hb,hw,rfl⟩
  exact sub_le_sub (le_csSup ⟨3,feasible_upper (mesh_mem hη.1 hn)⟩ hm) le_rfl

theorem optimum_gap_liminf :
    0 ≤ liminf (fun h => optimum h - leading (Int.fract (1/h))) (𝓝[>] (0:ℝ)) := by
  have hu : IsBoundedUnder (· ≤ ·) (𝓝[>] (0:ℝ))
      (fun h => optimum h - leading (Int.fract (1/h))) :=
    ⟨3-(Real.sqrt 2-1)/8,eventually_window.mono fun h hh =>
      sub_le_sub (optimum_le hh) (leading_range h).1⟩
  apply atWindow_error.liminf_eq.ge.trans
  exact liminf_le_liminf (eventually_window.mono fun _ hh =>
    sub_le_sub (benchmark_le hh) le_rfl) atWindow_error.isBoundedUnder_ge hu.isCobounded_flip

theorem optimum_liminf : (Real.sqrt 2-1)/8 ≤ liminf optimum (𝓝[>] (0:ℝ)) := by
  have hu : IsBoundedUnder (· ≤ ·) (𝓝[>] (0:ℝ)) optimum :=
    ⟨3,eventually_window.mono fun _ hh => optimum_le hh⟩
  rw [← benchmark_liminf]
  exact liminf_le_liminf (eventually_window.mono fun _ hh => benchmark_le hh)
    benchmark_below hu.isCobounded_flip

theorem optimum_limsup : (51*Real.sqrt 17-107)/1024 ≤ limsup optimum (𝓝[>] (0:ℝ)) := by
  have hu : IsBoundedUnder (· ≤ ·) (𝓝[>] (0:ℝ)) optimum :=
    ⟨3,eventually_window.mono fun _ hh => optimum_le hh⟩
  change periodPeak ≤ _
  rw [← benchmark_limsup]
  exact limsup_le_limsup (eventually_window.mono fun _ hh => benchmark_le hh)
    benchmark_below.isCobounded_flip hu

end LocalPollard.MeshWitness
