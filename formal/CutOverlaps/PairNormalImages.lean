import CutOverlaps.PairNormalMaps
import CutOverlaps.PairNormalFactor

/-! The projected dimension depends only on the kernel inside an
invariant subspace carrying all translations. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter Topology Set
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.MetricCode
open Transfer Components Phase Past Past.Dynamic
open Past.Quotient Packet Module
open Cells


variable {A K : Type*} [Fintype K] {s : A → RatioMark K} {c : A → Space K}
variable {V W T L : Plane K}

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    {p : Process A} (h : Report s c p)

include h
theorem Report.code_mem (l : invariant s L) (into : ∀ i, c i ∈ L) (w : Path A) :
    coding s c w ∈ L :=
  L.closed_of_finiteDimensional.mem_of_tendsto (h.tends w 0)
    (Eventually.of_forall fun n => affine_mem l into n w (L.zero_mem))

theorem Report.projected_order (l : invariant s L) (into : ∀ i, c i ∈ L)
    (v : invariant s V) (t : invariant s T) (le : V ⊓ L ≤ T) :
    projected s c p T ≤ projected s c p V := by
  obtain ⟨B,e⟩ := factor_on le
  have eq : ((law s c p).map (perpendicular V)).map B = (law s c p).map (perpendicular T) := by
    rw [Measure.map_map B.continuous.measurable (perpendicular V).continuous.measurable,
      law,Measure.map_map (B.continuous.measurable.comp
        (perpendicular V).continuous.measurable) h.measurable,
      Measure.map_map (perpendicular T).continuous.measurable h.measurable]
    exact congrArg p.law.map (funext fun w => e _ (h.code_mem l into w))
  letI : IsProbabilityMeasure (law s c p) :=
    Measure.isProbabilityMeasure_map h.measurable.aemeasurable
  letI : IsProbabilityMeasure ((law s c p).map (perpendicular V)) :=
    Measure.isProbabilityMeasure_map (perpendicular V).continuous.measurable.aemeasurable
  obtain ⟨S,_,full,dimS⟩ := (h.quotient V v).full
  have pos := (lt_of_le_of_ne (zero_le _) (Ne.symm (Ball.full_nonzero _ full))).trans_le
    (Measure.le_map_apply_image B.continuous.measurable.aemeasurable S)
  rw [eq] at pos
  apply (ENNReal.ofReal_le_ofReal_iff (show 0 ≤ projected s c p V from
    ENNReal.toReal_nonneg)).mp
  exact ((h.quotient T t).positive _ pos.ne').trans ((B.lipschitz.dimH_image_le S).trans_eq dimS)

theorem Report.projected_reduced (l : invariant s L) (into : ∀ i, c i ∈ L)
    (v : invariant s V) :
    projected s c p ((V ⊓ L) ⊔ Lᗮ) = projected s c p V := by
  have t := inv_sup (inv_inf v l) (inv_orthogonal l)
  refine le_antisymm (h.projected_order l into v t le_sup_left)
    (h.projected_order l into t v ?_)
  rw [meet_normal inf_le_right]
  exact inf_le_left

theorem Report.projected_normal (l : invariant s L) (into : ∀ i, c i ∈ L) :
    projected s c p Lᗮ = projected s c p ⊥ := by
  simpa only [bot_inf_eq,bot_sup_eq] using h.projected_reduced l into inv_bot

theorem Report.projected_span (l : invariant s L) (into : ∀ i, c i ∈ L) :
    projected s c p L = 0 := by
  have e : perpendicular L ∘ coding s c = fun _ => (0 : Space K) :=
    funext fun w => kills L (h.code_mem l into w)
  have q := h.quotient L l
  rw [law,Measure.map_map (perpendicular L).continuous.measurable h.measurable,e,
    Measure.map_const,measure_univ,one_smul] at q
  have t := q.positive {0} (by simp)
  rw [dimH_singleton,nonpos_iff_eq_zero,ENNReal.ofReal_eq_zero] at t
  exact le_antisymm t ENNReal.toReal_nonneg


end CutOverlaps.Dictionary.MetricCode
