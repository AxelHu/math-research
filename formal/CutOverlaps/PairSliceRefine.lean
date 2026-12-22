import CutOverlaps.PairMetricHistory

/-! The upper word-price estimate survives arbitrary extra readings.
The coarse output still has a bounded list after adjoining them
to the spelling. -/

noncomputable section
open Set MeasureTheory Filter Topology MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.Phase.ScaleData
open Components Cells Information Angles

variable {A X I : Type*} [MeasurableSpace A] [MetricSpace X] [MeasurableSpace X]
    {f : A → Action X} {s : Presentation f I} {p : Process A}
    (d : ScaleData s p) [CompactSpace X] [BorelSpace X]
    [Fintype A] [MeasurableSingletonClass A] [Nonempty A] [Fintype I]


omit [Nonempty A] in
theorem refined_upper {L : ℕ → ℕ} {a t : ℝ} (above : d.χ < a)
    (fine : ∀ᶠ n in atTop, n*a ≤ L n)
    {Z : ℕ → Cells (Path A)} (refines : ∀ n, (Z n).refines (s.coding.cell 0 (L n)))
    (gt : hiddenRate p (s.observed d.meas) < t) :
    ∀ᵐ x ∂p.law, ∀ᶠ n : ℕ in atTop, bill p (Z n) n x ≤ n*t := by
  obtain ⟨m,near⟩ := exists_lt_of_ciInf_lt gt
  obtain ⟨R,h⟩ := (s.observed d.meas).near_cost p.law (words A 1) (Grid.past A m)
    (sub_pos.mpr near)
  apply Readable.upper _ (h.trans_eq (add_sub_cancel _ _))
  intro ε pos
  obtain ⟨B,mB,small,G,recover,late⟩ := d.readable above fine m R ε pos
  refine ⟨B,mB,small,G,?_,late⟩
  intro n i hi x hx y hy
  exact recover n i hi x hx ⟨hy.1,refines n x hy.2.1,hy.2.2⟩

omit [BorelSpace X] [Nonempty A] in
theorem refined_rows {L : ℕ → ℕ} {a ε : ℝ} (below : a < d.χ)
    (coarse : ∀ᶠ n in atTop, (L n:ℝ) ≤ n*a)
    (Z : ℕ → Cells (Path A)) (he : 0 < ε) :
    ∀ᵐ x ∂p.law, ∀ᶠ n : ℕ in atTop,
      score p.law univ (s.coding.cell 0 (L n)) ((Z n).pair (words A n)) x ≤ n*ε := by
  obtain ⟨M,pos,short⟩ := s.prefix_rows
  have rows (n) : ShortRows (s.coding.cell 0 (L n)) ((Z n).pair (words A n))
      {x | s.fast n (L n) x} M := by
    intro x hx
    obtain ⟨F,card,all⟩ := short n (L n) x hx
    exact ⟨F,card,fun y hy => all y hy.2⟩
  obtain ⟨b,low,high⟩ := exists_between below
  have large := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (bits (1/(2*d.M))/(b-a)))
  apply rows_eventual rows pos _ he
  filter_upwards [d.rate] with x hx
  filter_upwards [hx.eventually_const_lt high,coarse,large,eventually_gt_atTop 0]
    with n speed up enough hn
  apply d.fast
  have fast := (lt_div_iff₀ (Nat.cast_pos.mpr hn)).mp speed
  linarith only [fast,up,(div_le_iff₀ (sub_pos.mpr low)).mp enough]


end CutOverlaps.Phase.ScaleData
