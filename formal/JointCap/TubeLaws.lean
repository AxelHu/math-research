import JointCap.TubeHorizon
import JointCap.GridSmallBridge

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Classical
variable [MeasurableSpace V] {μ : Measure V} {K : Set (V →L[ℝ] Y)}
  {X : Set V} {P : V →L[ℝ] Y} {η T q v ρ C L : ℝ}

variable [BorelSpace V] [IsProbabilityMeasure μ]
  [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] {a : Family V}

/-- The auxiliary probability theorem at every order below one. The
radius enlargement and the finite set of measures are fixed before
choosing the readout or scale. Order zero omits the mass factor. -/
theorem small_tube_laws (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i)
    (ht : ∀ i, 0 < a.duration i) (hx : a.Preserves X)
    (hK : IsCompact K) (hne : K.Nonempty) (hX : IsCompact X)
    (hμ : ∀ᵐ x ∂μ, x ∈ X) (hq : 0 ≤ q) (hq' : q < 1) (hv : 0 ≤ v)
    (hd : ∀ P ∈ K, (v : EReal) < gridUpperDimension μ P q) :
    ∃ w > v, ∃ δ > 0, ∃ C ≥ 1, ∃ L ≥ 1, FiniteTubeLaws μ K X δ q w C L := by
  obtain ⟨R, H, w, hR, hr, hH, ht', hw, hg⟩ :=
    gridGaps_gain ha hp ht hK hne hX hμ hq hd
  have hw' := hv.trans hw.le
  refine ⟨w, hw, SmallLocalCharges.tube_laws ?_ hX hμ hK hne hq hq' hw'⟩
  intro Q hQ
  obtain ⟨n, hn, c, hc, _, _, hJ, hb, he⟩ := hg Q hQ
  have hs := (neg_nonpos.mpr hH).trans (zero_le_one.trans hn)
  obtain ⟨d, had, hpr⟩ := stopped_pressure ha hp hc ht' hs hJ hb hw' he
  exact ⟨c, hc.valid ha, hc.preserves hx, hc.pos hp, R, zero_lt_one.trans_le hR, hr,
    n, hn, fun i => (hc.duration ht' hs i).1, d, had,
    one_le_moment_of_negative_pressure (hc.pos hp) (hc.valid ha).total hq' hpr⟩

omit [FiniteDimensional ℝ Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- A strict finite-scale certificate also yields the auxiliary laws
without an asymptotic dimension hypothesis. -/
theorem StrictCharges.small_laws {R n : ℝ} (h : StrictCharges a K R n q v)
    (ha : a.Valid μ K) (hp : ∀ i, 0 < a.p i) (ht : ∀ i, n ≤ a.duration i)
    (hx : a.Preserves X) (hR : 0 < R) (hr : ∀ x ∈ X, ‖x‖ ≤ R) (hn : 1 ≤ n)
    (hK : IsCompact K) (hne : K.Nonempty) (hX : IsCompact X)
    (hμ : ∀ᵐ x ∂μ, x ∈ X) (hq : 0 ≤ q) (hq' : q < 1) (hv : 0 ≤ v) :
    ∃ δ > 0, ∃ C ≥ 1, ∃ L ≥ 1, FiniteTubeLaws μ K X δ q v C L := by
  apply SmallLocalCharges.tube_laws _ hX hμ hK hne hq hq' hv
  intro Q hQ
  obtain ⟨d, hd, he⟩ := h Q hQ
  exact ⟨a, ha, hx, hp, R, hR, hr, n, hn, ht, d, hd,
    one_le_moment_of_negative_pressure hp ha.total hq' he⟩

end JointCap
