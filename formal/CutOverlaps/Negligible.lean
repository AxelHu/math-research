import CutOverlaps.Schedule

/-! Taking the two limits in the order of the proof. The remote
profile, typical set error, and constants may all depend on the
endpoint probability budget. -/

noncomputable section
open Filter Topology
namespace CutOverlaps

variable {ι : Type*} {l : Filter ι} {n : ι → ℕ}

theorem charge_limit {g : ι → ℝ} (m : ℕ) (η C : ℝ) {c : ℕ} (hc : 0 < c)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0)) (hn : Tendsto n l atTop)
    (hg : Tendsto g l (𝓝 0)) :
    Tendsto (fun i => (remoteBound C e c (n i) +
      allowance m (n i) (Real.sqrt η) (g i)) / (n i:ℝ)) l
      (𝓝 (factor m * (4 * Real.sqrt η))) := by
  have a := (remote_limit C hc he hn).add (allowance_limit m (Real.sqrt η) hn hg)
  simpa only [add_div,zero_add] using a

theorem negligible (m : ℕ) (hn : Tendsto n l atTop)
    {H : ι → ℝ} (pos : ∀ᶠ i in l, 0 ≤ H i)
    (bound : ∀ᶠ η : ℝ in 𝓝[>] 0,
      ∃ (c : ℕ) (C : ℝ) (e : ℕ → ℝ) (g : ι → ℝ),
        0 < c ∧ Tendsto e atTop (𝓝 0) ∧ Tendsto g l (𝓝 0) ∧
          ∀ᶠ i in l, H i ≤ remoteBound C e c (n i) +
            allowance m (n i) (Real.sqrt η) (g i)) :
    Tendsto (fun i => H i / (n i:ℝ)) l (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro b hb
    filter_upwards [pos] with i hi
    exact hb.trans_le (div_nonneg hi (by positivity))
  · intro b hb
    have z : ContinuousAt (fun t => factor m * (4 * Real.sqrt t)) (0:ℝ) := by fun_prop
    have t := z.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
    have ev := t.eventually (gt_mem_nhds (show factor m * (4 * Real.sqrt 0) < b by
      simpa using hb))
    obtain ⟨η,small,c,C,e,g,hc,he,hg,h⟩ := (ev.and bound).exists
    have y := (charge_limit m η C hc he hn hg).eventually (gt_mem_nhds small)
    filter_upwards [y,h] with i hi le
    exact (div_le_div_of_nonneg_right le (show 0 ≤ (n i:ℝ) by positivity)).trans_lt hi

end CutOverlaps
