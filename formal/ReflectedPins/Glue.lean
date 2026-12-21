import ReflectedPins.Gaps

/-! A first sublevel contact past the left endpoint is impossible. This also covers a zero endpoint. -/

noncomputable section
open Set Filter
open scoped Classical

namespace ReflectedPins


/-- Only short comparisons and comparisons across actual gaps are used. -/
theorem glue {S : Set ℝ} {Y : ℝ → ℝ} (hc : IsClosed S)
    (hn : ∀ x ∈ S, 0 ≤ x) (hy : ContinuousOn Y S)
    (short : ∀ v ∈ S, ∀ u ∈ S, v ≤ u → u ≤ 2*v → Y v ≤ Y u)
    (gap : ∀ v ∈ S, ∀ u ∈ S, 2*v ≤ u →
      (∀ z ∈ S, v < z → z < u → False) → Y v ≤ Y u) :
    MonotoneOn Y S := by
  intro v hv u hu hvu
  let K := S ∩ Icc v u
  have hk : IsCompact K := isCompact_Icc.inter_left hc
  let T := {x | x ∈ K ∧ Y x ≤ Y u}
  have ht : IsCompact T := hk.of_isClosed_subset
    (hk.isClosed.isClosed_le (hy.mono inter_subset_left) continuousOn_const) (fun _ h => h.1)
  obtain ⟨w,hw,hl⟩ := ht.exists_isLeast ⟨u,⟨hu,hvu,le_rfl⟩,le_rfl⟩
  rcases hw.1.2.1.eq_or_lt with h|h
  · exact (congrArg Y h).le.trans hw.2
  have prev (z : ℝ) (hz : z ∈ S) (hz' : v ≤ z) (hz'' : z < w) : 2*z < w := by
    by_contra! h'
    exact hz''.not_ge (hl (show z ∈ T from
      ⟨⟨hz,hz',hz''.le.trans hw.1.2.2⟩,(short z hz w hw.1.1 hz''.le h').trans hw.2⟩))
  have hhalf : v ≤ w/2 := by linarith only [prev v hv le_rfl h]
  obtain ⟨c,hc',hr⟩ := (isCompact_Icc.inter_left hc).exists_isGreatest
    (show (S ∩ Icc v (w/2)).Nonempty from ⟨v,hv,le_rfl,hhalf⟩)
  have hwc : c < w := by linarith only [hc'.2.2,hn _ hv,h]
  have empty (z : ℝ) (hz : z ∈ S) (hc : c < z) (hz' : z < w) : False := by
    have hzv := hc'.2.1.trans hc.le
    exact hc.not_ge (hr ⟨hz,hzv,by linarith only [prev z hz hzv hz']⟩)
  have hh := gap c hc'.1 w hw.1.1 (by linarith only [hc'.2.2]) empty
  exact (hwc.not_ge (hl (show c ∈ T from
    ⟨⟨hc'.1,hc'.2.1,hwc.le.trans hw.1.2.2⟩,hh.trans hw.2⟩))).elim

end ReflectedPins
