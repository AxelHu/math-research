import CutOverlaps.PairChartWords
import CutOverlaps.PairGraphWords

/-! A common open image domain for all words. A graph relation on
any set accumulating at a point of the core is sufficient. -/

noncomputable section
open Set Filter Topology Metric
namespace CutOverlaps.Growth.Charted
open Components Barrier AnalyticOverlaps.Field Elimination

variable {A : Type*} [Finite A] {g : A → ℂ → ℂ}
    {I J Ω : Set ℂ} {H : ℂ → ℂ} (r : RegularSystem g I J)
    (h : Coordinate Ω H) (sub : J ⊆ Ω)

include r h sub in
theorem graph_domain (conn : IsPreconnected I)
    (seed : Seed (fun a => rechart Ω H (g a)) (H '' I)) :
    ∃ U, IsOpen U ∧ H '' I ⊆ U ∧
      Differences (fun a => rechart Ω H (g a)) U ∧
      ∀ n w, AnalyticOnNhd ℂ (composeMaps (fun a => rechart Ω H (g a)) n w) U := by
  obtain ⟨x,hx⟩ : I.Nonempty := by
    obtain ⟨_,⟨x,hx,_⟩,_⟩ := seed
    exact ⟨x,hx⟩
  let W := connectedComponentIn (interior J) x
  have inside : I ⊆ W := conn.subset_connectedComponentIn hx r.inside
  have inc : W ⊆ J := (connectedComponentIn_subset _ _).trans interior_subset
  have wide := inc.trans sub
  have op : IsOpen W := isOpen_interior.connectedComponentIn
  have openU := h.image_open wide op
  have connected := isPreconnected_connectedComponentIn.image H (h.image_continuous wide)
  have forward (a) : MapsTo (g a) W W := fun _ hy => inside (r.forward a (inc hy))
  have forward' (a) := h.maps_rechart wide (forward a)
  have inverse : MapsTo (Function.invFunOn H Ω) (H '' W) W := by
    rintro _ ⟨y,hy,rfl⟩
    rwa [h.injective.leftInvOn_invFunOn (wide hy)]
  have smooth (a) : AnalyticOnNhd ℂ (rechart Ω H (g a)) (H '' W) := by
    have diff : DifferentiableOn ℂ (g a) W :=
      fun _ hz => (r.differentiable _ (inc hz)).differentiableWithinAt
    exact (h.analytic.mono wide).comp ((diff.analyticOnNhd op).comp
      (h.inverse_analytic.mono (image_mono wide)) inverse) ((forward a).comp inverse)
  have inj (a) : InjOn (rechart Ω H (g a)) (H '' W) := by
    rintro _ ⟨y,hy,rfl⟩ _ ⟨z,hz,rfl⟩ eq
    rw [h.rechart_at _ (wide hy),h.rechart_at _ (wide hz)] at eq
    exact congrArg H (r.injective a (inc hy) (inc hz)
      (h.injective (wide (forward a hy)) (wide (forward a hz)) eq))
  have eq := seed.on_connected smooth (image_mono inside) connected
  exact ⟨H '' W,openU,image_mono inside,
    eq.invariant_differences openU forward' smooth inj,analytic_words forward' smooth⟩

end CutOverlaps.Growth.Charted
