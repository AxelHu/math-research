import CutOverlaps.QuotientLocal

/-! The geometric criterion for dynamic pricing. Compactness
is used only on the open neighbourhoods just constructed. No
uniform numerical gap over all invariant subspaces is required. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
variable {A K : Type*} [Fintype K] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

theorem uniform_higher (hp : p.Positive) {D : ℝ}
    (dim : Ball.Exact (Natural.image r norm p) D) (gap : quotientGap p r norm D) :
    higher p r norm (D-1) := by
  choose t q ρ dt pq pr run using local_high p r norm hp dim gap
  let U (i : Axis K) := Metric.ball i.val (ρ i)
  have cover : Metric.sphere (0:Space K) 1 ⊆ ⋃ i, U i := by
    intro x hx
    have h : ‖x‖ = 1 := by simpa [Metric.mem_sphere] using hx
    exact Set.mem_iUnion.mpr ⟨⟨x,h⟩,Metric.mem_ball_self (pr _)⟩
  obtain ⟨T,localCover⟩ := (isCompact_sphere (0:Space K) 1).elim_finite_subcover
    U (fun _ => Metric.isOpen_ball) cover
  obtain ⟨t₀,room,le⟩ := smaller T t dt
  obtain ⟨q₀,pos,leq⟩ := smaller T q pq
  refine ⟨t₀,q₀,room,pos,?_⟩
  filter_upwards [eventually_all.mpr (fun i : ↥T => run i.val)] with k hk u
  obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp
    (localCover (show u.val ∈ Metric.sphere (0:Space K) 1 by
      simpa [Metric.mem_sphere] using u.property))
  have lower := hk ⟨i,hi⟩ u (Metric.mem_ball.mp h).le
  exact (leq i hi).trans (lower.trans (measureReal_mono
    (Set.compl_subset_compl.mpr (heavy_mono p r norm u k (le i hi)))))

theorem prices (hp : p.Positive) {D : ℝ} (hd : 1 ≤ D)
    (dim : Ball.Exact (Natural.image r norm p) D) (gap : quotientGap p r norm D) :
    twoPrices p s c ((D-1) * Natural.chi p s) :=
  two_prices p r norm hp (sub_nonneg.mpr hd) (uniform_lower p r norm dim)
    (uniform_higher p r norm hp dim gap)

theorem projected (hp : p.Positive) {D : ℝ} (hd : 1 ≤ D)
    (dim : Ball.Exact (Natural.image r norm p) D) (gap : quotientGap p r norm D) :
    ∃ w : ℝ, D-1 < w ∧ projectedTail p r norm w :=
  twoPrices.projected r norm p (sub_nonneg.mpr hd) (prices p r norm hp hd dim gap)

open StationaryCut Layout

theorem result [Nonempty K] (hp : p.Positive) {D : ℝ} (hd : 0 ≤ D)
    (dim : Ball.Exact (Natural.image r norm p) D)
    (zero : rateOf s p ≤ 0) (gap : 1 ≤ D → quotientGap p r norm D) :
    (∃ δ : ℝ, 0 < δ ∧ SmallProjection hp r c δ) ∧ AbsoluteRare hp r c :=
  twoPrices.result r norm p hp hd dim zero fun h => prices p r norm hp h dim (gap h)

end CutOverlaps.Dictionary.Past.Quotient
