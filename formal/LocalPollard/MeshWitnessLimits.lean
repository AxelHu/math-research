import LocalPollard.MeshWitnessExtrema

/-! Varying phases and arbitrary real windows. -/

open Set Filter
open scoped Topology
noncomputable section

open TerminalDensity TerminalDensity.LocalAdd
namespace LocalPollard.MeshWitness

open ArcReal PeriodicScore

variable {η h : ℝ} {s : ℕ → ℝ}

theorem loss_uniform (hs : ∀ᶠ n in atTop, s n ∈ Icc (0:ℝ) 1) :
    Tendsto (fun n => loss (s n) n - leading (s n)) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hm := (mesh_limit 0).mono_right nhdsWithin_le_nhds
  filter_upwards [hs, eventually_gt_atTop (0 : ℕ),
    hm.eventually (gt_mem_nhds (show (0 : ℝ) < ε/2 by positivity))] with n hη hn hu
  have he : mesh (s n) n ≤ mesh 0 n := by
    unfold mesh
    apply one_div_le_one_div_of_le (by positivity)
    exact add_le_add_right hη.1 _
  change mesh 0 n < ε/2 at hu
  rw [Real.dist_eq, sub_zero]
  exact lt_of_le_of_lt (witness hη hn).2 (by linarith only [he,hu,hε])

theorem loss_tendsto (hs : ∀ᶠ n in atTop, s n ∈ Icc (0:ℝ) 1) (hη : η ∈ Icc (0:ℝ) 1)
    (ht : Tendsto s atTop (𝓝 η)) :
    Tendsto (fun n => loss (s n) n) atTop (𝓝 (leading η)) := by
  have hv : Tendsto (fun n => leading (s n)) atTop (𝓝 (leading η)) :=
    (leading_continuous η hη).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨ht,hs⟩)
  simpa only [sub_add_cancel,zero_add] using (loss_uniform hs).add hv

theorem loss_limit (hη : η ∈ Icc (0:ℝ) 1) :
    Tendsto (loss η) atTop (𝓝 (leading η)) :=
  loss_tendsto (s := fun _ => η) (Eventually.of_forall fun _ => hη) hη tendsto_const_nhds

/-- One explicit family, with neither a limit-phase hypothesis nor a subsequence. -/
theorem varying_sequence (hs : ∀ n, s n ∈ Icc (0:ℝ) 1) :
    ∃ (P T : ℕ → ℝ → ℝ) (b : ℕ → ℝ),
      (∀ n : ℕ, 0 < n →
        let h := mesh (s n) n
        Band (P n) ∧ Profile (T n) ∧ b n ∈ Icc (0:ℝ) 1 ∧ Tested (T n) h (b n) ∧
          (∀ t, Tested (T n) h t ↔ t ≤ b n) ∧ Indicators (P n) (T n) h ∧
          |ratio (P n) (P n) (T n) h (b n) - leading (s n)| ≤ 3*h/2) ∧
      Tendsto (fun n => (sharpCost (mass (P n)) (mass (P n)) (b n) -
        triple (P n) (P n) (T n))/mesh (s n) n - leading (s n)) atTop (𝓝 0) := by
  refine ⟨fun n => (selected (s n) n).input, fun n => (selected (s n) n).test,
    fun n => (selected (s n) n).level,?_,loss_uniform (Eventually.of_forall hs)⟩
  intro n hn
  obtain ⟨⟨hp,ht,hb,hw,hm,hi⟩,he⟩ := witness (hs n) hn
  exact ⟨hp,ht,hb,hw,hm,hi,he⟩

def atWindow (h : ℝ) := selected (Int.fract (1/h)) ⌊1/h⌋₊
def benchmark (h : ℝ) := (atWindow h).value h

theorem decompose (hh : h ∈ Ioc (0:ℝ) 1) :
    0 < ⌊1/h⌋₊ ∧ Int.fract (1/h) ∈ Icc (0:ℝ) 1 ∧ mesh (Int.fract (1/h)) ⌊1/h⌋₊ = h := by
  have hi : 1 ≤ 1/h := (le_div_iff₀ hh.1).mpr (by linarith only [hh.2])
  refine ⟨(Nat.one_le_floor_iff _).mpr hi,
    ⟨Int.fract_nonneg _,(Int.fract_lt_one _).le⟩,?_⟩
  rw [mesh,natCast_floor_eq_intCast_floor (zero_le_one.trans hi),Int.floor_add_fract,one_div_one_div]

theorem atWindow_witness (hh : h ∈ Ioc (0:ℝ) 1) :
    (atWindow h).Valid h ∧ |benchmark h - leading (Int.fract (1/h))| ≤ 3*h/2 := by
  obtain ⟨hn,hη,he⟩ := decompose hh
  have hw := witness hη hn
  unfold loss at hw
  rw [he] at hw
  exact hw

theorem atWindow_error :
    Tendsto (fun h => benchmark h - leading (Int.fract (1/h))) (𝓝[>] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0 : ℝ) < ε/2 by positivity)),
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with h hh he hu
  change 0 < h at hh
  change h < ε/2 at he
  change h < 1 at hu
  rw [Real.dist_eq,sub_zero]
  exact lt_of_le_of_lt (atWindow_witness ⟨hh,hu.le⟩).2 (by linarith only [he,hε])

/-- The convention η = 1 and the canonical fractional part 0 agree
at the level of the limiting coefficient. -/
theorem benchmark_limit (hη : η ∈ Icc (0:ℝ) 1) :
    Tendsto (fun n => benchmark (mesh η n)) atTop (𝓝 (leading η)) := by
  have he (n : ℕ) : leading (Int.fract (1/mesh η n)) = leading η := by
    rw [mesh,one_div_one_div,Int.fract_natCast_add]
    rcases hη.2.eq_or_lt with h | h
    · rw [h,Int.fract_one,leading_zero,leading_one]
    rw [Int.fract_eq_self.mpr ⟨hη.1,h⟩]
  have ht := (atWindow_error.comp (mesh_limit η)).add_const (leading η)
  simpa only [Function.comp_def,he,sub_add_cancel,zero_add] using ht

end LocalPollard.MeshWitness
