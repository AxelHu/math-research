import JointCap.GridNormedSection
import JointCap.GridBlocks
import Mathlib.Data.EReal.Basic
import Mathlib.Order.LiminfLimsup

/-! Strict pointwise upper dimension bounds give large finite witnesses.
Each observation may choose a different scale. -/

noncomputable section

open Real MeasureTheory Filter Topology

namespace JointCap

/-- Any fixed additive cost can be absorbed along arbitrarily late times. -/
theorem limsup_linear_surplus {f : ℝ → ℝ} {v : ℝ}
    (hd : (v : EReal) < limsup (fun n : ℝ => ((f n / n : ℝ) : EReal)) atTop)
    (C N : ℝ) : ∃ n ≥ N, 0 < n ∧ v * n + C < f n := by
  obtain ⟨w, hw, hw'⟩ := EReal.exists_between_coe_real hd
  have hgap := sub_pos.mpr (EReal.coe_lt_coe_iff.mp hw)
  have hf := frequently_lt_of_lt_limsup (h := hw')
  have ht : ∀ᶠ n : ℝ in atTop, N ≤ n ∧ 0 < n ∧ C / n < w - v :=
    (eventually_ge_atTop N).and ((eventually_gt_atTop 0).and
      ((entropyGap_rate C).eventually (gt_mem_nhds hgap)))
  obtain ⟨n, hlarge, hn, hn', hsmall⟩ := (hf.and_eventually ht).exists
  have hl := (lt_div_iff₀ hn').mp (EReal.coe_lt_coe_iff.mp hlarge)
  have hs := (div_lt_iff₀ hn').mp hsmall
  exact ⟨n, hn, hn', by linarith only [hl, hs]⟩

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  [MeasurableSpace V] [MeasurableSpace Y]
  {μ : Measure V} {K : Set (V →L[ℝ] Y)} {P : V →L[ℝ] Y} {a : Family V}
  {X : Set V} {R H M q v : ℝ}

/-- The unshifted histogram uses one coordinate chart, fixed for all times. -/
def projectedGridEntropy (μ : Measure V) (P : V →L[ℝ] Y) (q n : ℝ) : ℝ :=
  let d := Module.finrank ℝ Y
  lawRenyi (cellProbability (μ.map P) (cubeLabel (cubeSide d) n 0 ∘ targetChart Y)) q

def gridUpperDimension (μ : Measure V) (P : V →L[ℝ] Y) (q : ℝ) : EReal :=
  limsup (fun n : ℝ => ((projectedGridEntropy μ P q n / n : ℝ) : EReal)) atTop

/-- The scale can absorb an additional cost A, for instance the cost of
transferring to all sufficiently close linear observations. -/
theorem projected_grid_surplus (hp : ∀ i, 0 < a.p i)
    (hs : ∀ n, 0 < n → ChartComparison a μ K (targetChart Y)
      (cubeSide (Module.finrank ℝ Y)) R H M n)
    (hP : P ∈ K) (hq : 0 ≤ q) (hd : (v : EReal) < gridUpperDimension μ P q)
    (A N : ℝ) :
    let d := Module.finrank ℝ Y
    let L := targetChart Y
    let c := cubeSide d
    let J := chartBudget L c R M
    ∃ n ≥ N, 0 < n ∧ ∃ b, Family.First a n b ∧
      (∀ Q ∈ K, GridWindows b Q R n (n + H) (centerCube b Q L c n 0) J) ∧
      v * (n + H) + log J + A < gridRenyi b (centerCube b P L c n 0) q := by
  let d := Module.finrank ℝ Y
  let L := targetChart Y
  let c := cubeSide d
  let J := chartBudget L c R M
  let C := log (cubeNeighborCount (Fintype.card (Fin d)) c (‖L‖ * M * R))
  obtain ⟨n, hn, hn', hg⟩ := limsup_linear_surplus (f := projectedGridEntropy μ P q)
    hd (v * H + log J + A + C) N
  obtain ⟨b, hb, hw⟩ := hs n hn'
  refine ⟨n, hn, hn', b, hb, fun Q hQ => (hw Q hQ 0).1, ?_⟩
  have he := (hw P hP 0).2.finite q hq
  rw [grid_lawRenyi (hb.pos hp)] at he
  change |projectedGridEntropy μ P q n - gridRenyi b (centerCube b P L c n 0) q| ≤ C at he
  change v * (n + H) + log J + A < gridRenyi b (centerCube b P L c n 0) q
  linarith only [hg, (abs_le.mp he).2]

theorem gridGaps_of_comparison (hp : ∀ i, 0 < a.p i)
    (hs : ∀ n, 0 < n → ChartComparison a μ K (targetChart Y)
      (cubeSide (Module.finrank ℝ Y)) R H M n)
    (hq : 0 ≤ q) (hd : ∀ P ∈ K, (v : EReal) < gridUpperDimension μ P q) :
    GridGaps a K R H q v (Fin (Module.finrank ℝ Y) → ℤ) := by
  intro P hP
  obtain ⟨n, hn, _, b, hb, hw, hg⟩ := projected_grid_surplus hp hs hP hq (hd P hP) 0 1
  rw [add_zero] at hg
  exact ⟨n, hn, b, hb, _, _, (hw P hP).pos, (hw P hP).bound, hg⟩

variable [BorelSpace V] [BorelSpace Y] [IsProbabilityMeasure μ]

/-- The carrier bound, duration bound, mesh and clique budget are supplied
by the compact data. There is no common starting scale in the hypotheses. -/
theorem gridGaps_of_upper (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i)
    (ht : ∀ i, 0 < a.duration i) (hK : IsCompact K) (hne : K.Nonempty)
    (hX : IsCompact X) (hμ : ∀ᵐ x ∂μ, x ∈ X) (hq : 0 ≤ q)
    (hd : ∀ P ∈ K, (v : EReal) < gridUpperDimension μ P q) :
    ∃ R H : ℝ, 1 ≤ R ∧ (∀ x ∈ X, ‖x‖ ≤ R) ∧ 0 ≤ H ∧ (∀ i, a.duration i ≤ H) ∧
      GridGaps a K R H q v (Fin (Module.finrank ℝ Y) → ℤ) := by
  obtain ⟨R, H, _, hR, hx, hH, _, hs⟩ := normed_grid_comparison ha hp ht hK hne hX hμ
  obtain ⟨j, hj⟩ := hH.1
  have hH₀ := (ht j).le.trans_eq hj
  exact ⟨R, H, hR, hx, hH₀, fun i => hH.2 ⟨i, rfl⟩, gridGaps_of_comparison hp hs hq hd⟩

end JointCap
