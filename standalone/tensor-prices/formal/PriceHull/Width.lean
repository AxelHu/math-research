module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Strict growth of mean width

We integrate finite support functions against any measure positive on
nonempty open sets and having a finite first moment. This includes the
Gaussian law with any positive normalization.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Hull

open RealInnerProductSpace MeasureTheory Set

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ι] [Nonempty ι]

def adjoin {α : Type*} (p : ι → α) (z : α) : Option ι → α := fun i => i.elim z p

def supportValue (p : ι → E) (g : E) :=
  Finset.univ.sup' Finset.univ_nonempty fun i => ⟪g, p i⟫

theorem support_continuous (p : ι → E) : Continuous (supportValue p) :=
  Continuous.finset_sup'_apply (f := fun i g => ⟪g, p i⟫) Finset.univ_nonempty
    (fun _ _ => continuous_id.inner continuous_const)

theorem support_adjoin_le (p : ι → E) (z : E) (g : E) :
    supportValue p g ≤ supportValue (adjoin p z) g := by
  refine Finset.sup'_le Finset.univ_nonempty _ (fun i _ => ?_)
  exact Finset.le_sup' (fun j => ⟪g, adjoin p z j⟫) (Finset.mem_univ (some i))

theorem support_adjoin_strict [CompleteSpace E] (p : ι → E) {z : E}
    (hz : z ∉ convexHull ℝ (range p)) :
    ∃ g, supportValue p g < supportValue (adjoin p z) g := by
  obtain ⟨f,u,ha,hb⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ _) ((finite_range p).isClosed_convexHull ℝ) hz
  let g := (InnerProductSpace.toDual ℝ E).symm f
  have eq (a : E) : ⟪g,a⟫ = f a := InnerProductSpace.toDual_symm_apply
  refine ⟨g, lt_of_lt_of_le (b := ⟪g,z⟫) ?_ ?_⟩
  · refine (Finset.sup'_lt_iff _).mpr (fun i _ => ?_)
    rw [eq, eq]
    exact (ha _ (subset_convexHull ℝ _ (mem_range_self i))).trans hb
  · exact Finset.le_sup' (fun j => ⟪g, adjoin p z j⟫) (Finset.mem_univ none)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E}

omit [FiniteDimensional ℝ E] in
theorem support_integrable (p : ι → E) (hint : Integrable (fun g => ‖g‖) μ) :
    Integrable (supportValue p) μ := by
  apply (hint.mul_const (∑ i, ‖p i‖)).mono' (support_continuous p).aestronglyMeasurable
  refine ae_of_all μ (fun g => ?_)
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := ι))
    (fun j => ⟪g,p j⟫)
  change ‖supportValue p g‖ ≤ ‖g‖ * _
  rw [supportValue, he, Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (Finset.single_le_sum (f := fun j => ‖p j‖) (fun _ _ => norm_nonneg _) hi) (norm_nonneg _))

theorem strict_width [μ.IsOpenPosMeasure] (p : ι → E) {z : E}
    (hz : z ∉ convexHull ℝ (range p)) (hint : Integrable (fun g => ‖g‖) μ) :
    (∫ g, supportValue p g ∂μ) < ∫ g, supportValue (adjoin p z) g ∂μ := by
  obtain ⟨g,hg⟩ := support_adjoin_strict p hz
  have hi := support_integrable p hint
  have ha := support_integrable (adjoin p z) hint
  apply sub_pos.mp
  rw [← integral_sub ha hi]
  exact integral_pos_of_integrable_nonneg_ne_zero
    ((support_continuous _).sub (support_continuous _)) (ha.sub hi)
    (fun x => sub_nonneg.mpr (support_adjoin_le p z x))
    (x := g) (sub_pos.mpr hg).ne'

end PhasePrices.Hull
