import JointCap.CompactBlocks

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Classical

variable [MeasurableSpace V] {μ : Measure V} {K : Set (V →L[ℝ] Y)}
  {X : Set V} {P : V →L[ℝ] Y} {η T q v ρ C : ℝ} {ι : Type*}

variable [BorelSpace V] {B : Type*} {R H : ℝ} {a : Family V}

/-- Each reference map has its own first crossing and labels. The block
length and the size of the strict surplus need not be uniform. -/
def GridGaps (a : Family V) (K : Set (V →L[ℝ] Y)) (R H q v : ℝ) (B : Type*) : Prop :=
  ∀ P ∈ K, ∃ n ≥ (1 : ℝ), ∃ b, Family.First a n b ∧
    ∃ (k : b.I → B) (J : ℝ), 0 < J ∧ GridBound b P R n k J ∧
      v * (n + H) + log J < gridRenyi b k q

/-- Finite order, with a prescribed exponent. -/
theorem common_grid_moment (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i)
    (hx : a.Preserves X) (hX : ∀ x ∈ X, ‖x‖ ≤ R)
    (hH₀ : 0 ≤ H) (hH : ∀ i, a.duration i ≤ H)
    (hK : IsCompact K) (hq : 1 < q) (hv : 0 ≤ v) (hg : GridGaps a K R H q v B) :
    CommonBlocks μ K X v (pure q) K := by
  apply compact_blocks hK
  intro P hP
  obtain ⟨n, hn, b, hstop, k, J, hJ, hb, hgap⟩ := hg P hP
  have hl := hstop.duration hH (by linarith : -H ≤ n)
  have hvalid := hstop.valid ha
  obtain ⟨c, hc, hpr⟩ := stopped_pressure ha hp hstop hH (by linarith) hJ hb hv hgap
  have hpos := blockMoment_pos (hstop.pos hp) hvalid.total c q v
  rw [blockPressure, if_neg hq.ne', div_lt_iff₀ (sub_pos.mpr hq), zero_mul] at hpr
  refine ⟨exp (-n), exp_pos _, n + H, ?_⟩
  rw [Filter.eventually_pure]
  refine ⟨blockMoment b c q v, hpos.le, (log_neg_iff hpos).mp hpr, ?_⟩
  refine ⟨⟨b, c, hvalid, hstop.pos hp, hstop.preserves hx, ?_, hc.pos, le_rfl, ?_⟩⟩
  · exact fun i => ⟨hn.trans (hl i).1, (hl i).2⟩
  · intro F y r hf hr
    exact charge hc hf (hr.trans (exp_le_exp.mpr (by linarith))) hX hvalid.contract
      (fun i => (hl i).1)

/-- Shannon gaps give a common perturbation radius and time cap for
every sufficiently small positive tilt, before one fixes the order. -/
theorem common_shannon_tilt (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i)
    (hx : a.Preserves X) (hX : ∀ x ∈ X, ‖x‖ ≤ R)
    (hH₀ : 0 ≤ H) (hH : ∀ i, a.duration i ≤ H)
    (hK : IsCompact K) (hv : 0 ≤ v) (hg : GridGaps a K R H 1 v B) :
    CommonBlocks μ K X v (Filter.map (fun α : ℝ => 1 + α) (𝓝[>] 0)) K := by
  apply compact_blocks hK
  intro P hP
  obtain ⟨n, hn, b, hstop, k, J, hJ, hb, hgap⟩ := hg P hP
  rw [gridRenyi, if_pos rfl] at hgap
  have hl := hstop.duration hH (by linarith : -H ≤ n)
  obtain ⟨hvalid, hpres, c, hc, htilt, hcap⟩ :=
    stopped_certificate ha hp hx hX hstop hH (by linarith) hJ hb hv hgap
  refine ⟨exp (-n), exp_pos _, n + H, ?_⟩
  rw [Filter.eventually_map]
  filter_upwards [htilt] with α hα
  refine ⟨_, (blockMoment_pos (hstop.pos hp) hvalid.total c (1 + α) v).le, hα, ?_⟩
  refine ⟨⟨b, c, hvalid, hstop.pos hp, hpres, ?_, hc, le_rfl, ?_⟩⟩
  · exact fun i => ⟨hn.trans (hl i).1, (hl i).2⟩
  · intro F y r hf hr
    exact hcap _ _ _ hf (hr.trans (exp_le_exp.mpr (by linarith)))

end JointCap
