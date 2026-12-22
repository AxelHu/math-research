import CutOverlaps.PairMetricFibre
import CutOverlaps.PastBadMeasure
import Mathlib.MeasureTheory.Measure.Support

/-! Dimension loss under any orthogonal projection is no greater
than its kernel dimension. Both exact dimensions are inputs here.
The next step obtains them from the similarity dynamics. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic

open Past.Quotient Packet Module

variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (p : Process A)

theorem crowded_meas (B : Endo K) (t : ℝ) (k : ℕ) :
    MeasurableSet (crowded p r norm B k 1 t) :=
  measurableSet_lt measurable_const (local_meas p.law _ (shadow_meas r norm B) _)

theorem crowded_typical (B : Endo K) {E t : ℝ}
    (exactDim : Ball.Exact (p.law.map (shadow r norm B)) E) (lt : E < t) :
    Tendsto (fun k => p.law.real (crowded p r norm B k 1 t)ᶜ) atTop (𝓝 0) := by
  let X := shadow r norm B
  have mx : Measurable X := shadow_meas r norm B
  have mp : MeasurePreserving X p.law (p.law.map X) := ⟨mx,rfl⟩
  letI := Measure.isProbabilityMeasure_map (μ := p.law) mx.aemeasurable
  have live : ∀ᵐ z ∂(p.law.map X), z ∈ (p.law.map X).support := Measure.support_mem_ae
  apply rare_events p.law (fun k => (crowded_meas r norm p B t k).compl)
  filter_upwards [mp.quasiMeasurePreserving.ae live,radius_info p.law X mx exactDim one_pos]
    with x hx lim
  filter_upwards [lim.eventually_lt_const lt,eventually_gt_atTop 0] with k hk pk
  apply not_not.mpr
  change tolerance (t*k) < localMass p.law X (1 * period k) x
  rw [local_map p.law X mx]
  have pos := (Measure.mem_support_iff_forall _).mp hx _
    (Metric.ball_mem_nhds _ (mul_pos one_pos (period_pos k)))
  have live' : 0 < (p.law.map X).real (Metric.ball (X x) (1 * period k)) :=
    ENNReal.toReal_pos pos.ne' (measure_ne_top _ _)
  by_contra! le
  have order := (Ball.order live' (tolerance_pos _)).mpr le
  rw [Angles.bits_tolerance] at order
  exact ((div_lt_iff₀ (show 0 < (k:ℝ) by positivity)).mp hk).not_ge order

theorem dimension_loss (V : Plane K) {D E : ℝ} (dim : Ball.Exact (Natural.image r norm p) D)
    (proj : Ball.Exact ((Natural.image r norm p).map (perpendicular V)) E) :
    D ≤ (finrank ℝ V : ℝ) + E := by
  by_contra! bad
  obtain ⟨t,lo,mid⟩ := exists_between (show E < D - finrank ℝ V by linarith only [bad])
  obtain ⟨b,sep,hi⟩ := exists_between (show (finrank ℝ V : ℝ) + t < D by linarith only [mid])
  let B := perpendicular V
  have exactDim : Ball.Exact (p.law.map (shadow r norm B)) E := by
    rw [Natural.image,Measure.map_map B.continuous.measurable (Natural.measurable r norm)] at proj
    exact proj
  let fee := Fintype.card (K → Fin 7) / Real.log 2 + (finrank ℝ V:ℝ) * (3 / Real.log 2)
  have frac : (0:ℝ) < 1/4 := by norm_num
  have good := exact_diffuse p.law (Natural.code r norm) (Natural.measurable r norm)
    dim hi (radius V) (radius_pos V) _ frac
  have full := crowded_typical r norm p B exactDim lo
  have clash := small_bound (sub_pos.mpr sep) frac fee
  obtain ⟨k,⟨A₀,ma,out,thinSet⟩,large,cheap⟩ :=
    (good.and ((full.eventually_lt_const frac).and clash)).exists
  let S := crowded p r norm B k 1 t
  let G := S ∩ A₀
  have mS : MeasurableSet S := crowded_meas _ _ _ _ _ _
  have mg : MeasurableSet G := mS.inter ma
  have thinG : thin p.law (Natural.code r norm) G k (radius V) b :=
    fun _ inc => thinSet _ (inc.trans inter_subset_right)
  have low := thin_cost p.law _ mg thinG _ (recover r norm V)
  have top := fibre_cost p.law mg ((transverse r norm B).cells k (2*1) Finset.univ)
    (fibre r norm V) (fibre_small r norm V) k Finset.univ
  rw [Finset.card_univ,show Fintype.card (Axes V) = finrank ℝ V from Fintype.card_fin _] at top
  have charge := crowded_cost p r norm one_pos mg
    (show G ⊆ crowded p r norm B k 1 t from inter_subset_left)
  have small : p.law.real G ≤ 1/4 := by
    apply cheap
    unfold fee
    linarith only [low.trans top,charge]
  have sub : S ⊆ G ∪ A₀ᶜ := fun x hx => by
    by_cases h : x ∈ A₀
    · exact Or.inl ⟨hx,h⟩
    exact Or.inr h
  have le := (measureReal_mono (μ := p.law) sub).trans
    ((measureReal_union_le _ _).trans (add_le_add small out))
  change p.law.real Sᶜ < 1/4 at large
  rw [probReal_compl_eq_one_sub mS] at large
  linarith only [le,large]

end CutOverlaps.Dictionary.MetricCode
