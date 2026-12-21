import CutOverlaps.ProductBands

/-! A common observation at one grid level now gives a chart
at every retained cell. The endpoints of the chart follow from
the initial diameter and the localization at the tested point. -/

noncomputable section
open Set MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Geometric
open Components Grid Phase

theorem strict_tolerance : StrictAnti tolerance :=
  fun _ _ h => Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (neg_lt_neg h)

universe uX

variable {X : Type uX} {A ι : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [MetricSpace X] [CompactSpace X] {f : A → Action X}
    {p : Process A} {ν : ι → Measure (Future A)} {j : ι} {ε η t β : ℝ}
    {b a N D M h : ℕ} {e : Ends p ν ε η} {l : Selection e j b N β}
    {F O V : Cells (Path A)}

theorem charts (w : Window A a N D M h t)
    (accurate : Accurate f b F (period (2*(D*N)))) (apart : Apart f b V (tolerance t))
    (tests : ∀ z ∈ l.G, Nonempty (ProductTests f (experiment p b (ν j)) l.WH O
      ((F.pair l.H).atPoint z) b N a D M β)) :
    Charts.{uX,_,_} l F V O := by
  intro z hz
  obtain ⟨s⟩ := tests z hz.2.1
  refine ⟨{
    X := Scaled X s.factor
    x := coordinates f b s.center s.factor
    lo := D*N
    hi := h
    order := w.lo
    narrow := ?_
    resolves := ?_
    probes := fun k start stop => (s.bands l.size w start stop).mono inter_subset_left }⟩
  · rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    rw [distance]
    apply gap_small s.upper
    apply accurate
    rw [F.stable hv.1.1]
    exact hu.1.1
  intro u hu v hv close
  by_contra notsame
  have far := apart v u notsame
  rw [dist_comm] at far
  have localized := s.localized u hu.1 v hv.1 t w.nn w.allowed far
  rw [distance] at close
  have lower := le_mul_of_one_le_left (dist_nonneg :
    0 ≤ dist ((multiply f b u).map s.center) ((multiply f b v).map s.center)) s.lower
  exact (strict_tolerance w.far).not_ge ((localized.trans lower).trans close)

end CutOverlaps.Geometric
