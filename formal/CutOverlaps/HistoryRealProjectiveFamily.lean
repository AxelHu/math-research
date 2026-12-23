import CutOverlaps.HistoryRealProjectiveTube

/-! Realize a given real analytic IFS inside any specified open
neighborhood of the whole interval. -/
noncomputable section
open Set Filter Topology Metric RealMultipliers MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.Pressure DistinctPressure.Pressure.Interval
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets.IntervalCase
variable {A : Type*} {G : Generators A} {f : A → ℂ → ℂ} {Ω : Set ℂ} {K : Set unitInterval}
    {x y : ℂ} {n : ℕ}

open AnalyticOverlaps.Field

structure Bridge (G : Generators A) where
  f : A → ℂ → ℂ
  Ω : Set ℂ
  F : OpenFamily Ω f
  trace : Lift.Trace G.map f unitInterval
  sub : base ⊆ Ω
  geo : Shape Ω f 1

theorem open_system {r : ℝ} (hr : 0 < r)
    (tube : ∀ j, TubeBranch (thickening r base) (f j))
    (T : Lift.Trace G.map f unitInterval)
    (bound : ∀ i, ∀ x ∈ unitInterval, 0 < |deriv (G.map i) x| ∧ |deriv (G.map i) x| < 1)
    (moves : ¬ ∃ x ∈ unitInterval, ∀ i, G.map i x = x) :
    OpenFamily (thickening r base) f := by
  have inside := self_subset_thickening hr base
  have conn : IsConnected (thickening r base) :=
    ⟨live.mono inside,((Lift.line_convex (convex_Icc (0:ℝ) 1)).thickening r).isPreconnected⟩
  have valid (i) := inner hr (T.forward G.mapsTo i) (tube i)
  refine ⟨isOpen_thickening,conn,fun i => ⟨(tube i).maps,(tube i).injective,
    (tube i).analytic,(valid i).2⟩,fun i => (valid i).1,?_⟩
  intro x hx
  by_contra! eq
  have no : x ∉ base := fun b => T.moves moves ⟨x,b,eq⟩
  have letters : Nonempty A := by
    by_contra empty
    exact moves ⟨0,⟨le_rfl,zero_le_one⟩,fun i => (empty ⟨i⟩).elim⟩
  let a := letters.some
  obtain ⟨y,hy,fix⟩ := (interval_branch T (Subset.refl _) G.mapsTo bound a).fixed zero_lt_one
  obtain ⟨ρ,_,small,rule⟩ := (tube a).upper
  have zero := rule x hx y (inside hy)
  rw [fix,eq] at zero
  have nz : x ≠ y := fun h => no (h ▸ hy)
  exact (mul_lt_of_lt_one_left (norm_pos_iff.mpr (sub_ne_zero.mpr nz)) small).not_ge zero

theorem lift [Fintype A] [Nonempty A]
    (an : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (moves : ¬ ∃ x ∈ unitInterval, ∀ i, G.map i x = x)
    {U : Set ℂ} (op : IsOpen U) (incl : base ⊆ U) : ∃ b : Bridge G, b.Ω ⊆ U := by
  obtain ⟨f,T⟩ := Lift.trace an
  have bound := (Markers.interval G an).slope
  have branch : ∀ i, IntervalBranch 0 1 (f i) :=
    interval_branch T (Subset.refl _) G.mapsTo bound
  obtain ⟨d,hd,work⟩ := common_tubes (Classical.arbitrary A) branch zero_lt_one
  obtain ⟨e,he,sub⟩ := solid.exists_thickening_subset_open op incl
  let r := min d e
  have hr : 0 < r := lt_min hd he
  have tube := work r hr (min_le_left _ _)
  have inside := self_subset_thickening hr base
  exact ⟨⟨f,_,open_system hr tube T bound moves,T,inside,axis inside isOpen_thickening tube⟩,
    (thickening_mono (min_le_right d e) _).trans sub⟩

end CutOverlaps.History.Sets.IntervalCase
