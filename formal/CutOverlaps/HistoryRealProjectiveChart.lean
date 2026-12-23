import CutOverlaps.HistoryRealProjectiveCore

/-! Shrink the domain once to include an injective extension of
the real projective coordinate. Only the cross-multiplied identities
are extended analytically, so poles need no preliminary screening. -/
noncomputable section
open Set Filter Topology Metric RealMultipliers MobiusOverlaps.Cuts DistinctPressure
open DistinctPressure.Pressure DistinctPressure.Pressure.Interval
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets.IntervalCase
variable {A : Type*} {G : Generators A} {f : A → ℂ → ℂ} {Ω : Set ℂ} {K : Set unitInterval}
    {x y : ℂ} {n : ℕ}

structure ProjectiveLift (G : Generators A) extends Bridge G where
  H : ℂ → ℂ
  hol : AnalyticOnNhd ℂ H Ω
  inj : InjOn H Ω
  cross : ∀ i : A, ∃ a b c d : ℂ, a*d-b*c ≠ 0 ∧
    ∀ x ∈ unitInterval, H (f i x) * (c * H x + d) = a * H x + b

open AnalyticOverlaps.Field in
theorem realize [Fintype A] [Nonempty A]
    (an : ∀ i, AnalyticOnNhd ℝ (G.map i) unitInterval)
    (moves : ¬ ∃ x ∈ unitInterval, ∀ i, G.map i x = x)
    (project : Markers.Projective G.map) : Nonempty (ProjectiveLift G) := by
  obtain ⟨h,smooth,nz,step⟩ := project
  obtain ⟨H,trace⟩ := Lift.lift smooth
  have ext : AnalyticOnNhd ℂ H base := by
    rintro _ ⟨x,hx,rfl⟩
    exact (trace x hx).1
  have one : InjOn H base := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ same
    rw [(trace _ hx).2.1,(trace _ hy).2.1] at same
    exact congrArg Complex.ofReal (Markers.inj smooth nz hx hy (Complex.ofReal_injective same))
  have reg : ∀ z ∈ base, deriv H z ≠ 0 := by
    rintro _ ⟨x,hx,rfl⟩
    rw [(trace _ hx).2.2]
    exact Complex.ofReal_ne_zero.mpr (nz _ hx)
  obtain ⟨r,hr,e⟩ := compact_injective_tube solid ext one reg
  obtain ⟨s,hs,hol⟩ := realInterval.analytic_tube (l := 0) (r := 1) ext
  obtain ⟨b,sub⟩ := lift an moves isOpen_thickening (self_subset_thickening (lt_min hr hs) base)
  refine ⟨⟨b,H,hol.mono (sub.trans (thickening_mono (min_le_right _ _) _)),
    (e _ (min_le_left r s)).1.mono sub,?_⟩⟩
  intro i
  obtain ⟨a,d,c,u,det,rule⟩ := step i
  refine ⟨a,d,c,u,by exact_mod_cast det,?_⟩
  intro x hx
  obtain ⟨clear,val⟩ := rule x hx
  rw [b.trace.eq i x hx,(trace _ (G.mapsTo i hx)).2.1,(trace _ hx).2.1]
  exact_mod_cast (eq_div_iff clear).mp val

end CutOverlaps.History.Sets.IntervalCase
