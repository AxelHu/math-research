import CutOverlaps.AnchorBudget

/-! The starting report has entropy at most the projection
slope plus an arbitrarily small linear allowance. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
namespace CutOverlaps.Anchor
open Components Angles Phase Cells Decision TestGeometry

variable {A 𝕜 K : Type*} [RCLike 𝕜] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype K] {g : A → 𝕜 → 𝕜} {I J : Set 𝕜}
    {r : RegularSystem g I J} (s : Presentation r.inner K) [CompactSpace I]
    (d : Distortion.Data g I) (p : Process A)

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

include d in
theorem entropy_bound (u v : Path A) {l a c w ε : ℝ} (hl : 0 < l)
    (nn : 0 < a) (below : a < s.lyapunov p) (hc : 0 < c) (hw : 0 < w) (gap : c < w+a)
    (room : (s.ratio p+l)*c + l*Grid.symbolBits (Fintype.card A) +
      l*Grid.symbolBits (Fintype.card A) + Fintype.card K*w + Fintype.card K*w <
        s.projectionEntropy p + ε) :
    ∀ᶠ n : ℕ in atTop, entropyOf p
      (code s u v a n (n-Signal.linearLevel l n) (Signal.linearLevel l n)
        (Signal.linearLevel c n)) ≤ (s.projectionEntropy p+ε)*n := by
  have live : I.Nonempty := ⟨_,(s.point u).property⟩
  have speed := s.lyapunov_positive d live (Subset.refl _) p
  have ratio : 0 ≤ s.ratio p := div_nonneg (s.projection_bounds p).1 speed.le
  have price : 0 ≤ Grid.symbolBits (Fintype.card A) :=
    div_nonneg (Real.log_nonneg (by exact_mod_cast (show 1 ≤ Fintype.card A from
      Fintype.card_pos))) log_two_pos.le
  have cash := funds hl hc hw ratio (Nat.cast_nonneg _) price room
  have which := typical s d p (s.point u) nn.le below hl
  have nearby := pay_width gap hc.le hw (width d) (mul_nonneg (sq_nonneg _) Metric.diam_nonneg)
  have fine := Signal.diverge hc
  have grids := ((s.grid_limit d live (Subset.refl _) p).comp fine).eventually
    (gt_mem_nhds (lt_add_of_pos_right _ hl))
  filter_upwards [cash,which,nearby,grids,fine.eventually (eventually_gt_atTop 0)]
    with n pay bad near small large
  let Y := s.coding.cell 0 (Signal.linearLevel c n)
  have output : entropyOf p Y ≤ (s.ratio p+l)*Signal.linearLevel c n :=
    ((div_lt_iff₀ (by positivity : (0:ℝ) < Signal.linearLevel c n)).mp small).le
  let m := Signal.linearLevel l n
  have total := bill s.coding p (tame_stable g (s.point u) a n) (n-m) m
    (Signal.linearLevel c n) u v Y (fun z => location_price s d p z (s.point u) near)
  have extra := mul_le_mul_of_nonneg_right bad (mul_nonneg (Nat.cast_nonneg n) price)
  exact total.trans ((add_le_add (add_le_add (add_le_add
    (add_le_add output (add_le_add le_rfl extra)) le_rfl) le_rfl) le_rfl).trans pay)

end CutOverlaps.Anchor
