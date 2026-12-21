import CutOverlaps.QuotientImage

/-! Statement (4) for actual affine compositions, with the
same basis words, neighbourhood and exponent at every fixed
radius multiple. No rank assumption on the perturbed orbit
span is needed. -/
noncomputable section
open MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical RealInnerProductSpace Function
namespace CutOverlaps.Dictionary.Past.Quotient
open Transfer Packet Components Phase Dynamic
variable {A K : Type*} [Fintype K] [Fintype A] [Nonempty A]
    [MeasurableSpace A] [MeasurableSingletonClass A] (p : Process A)
    {s : A → RatioMark K} {c : A → Space K}
    (r : ClockRange s) (norm : Layout.normalized s c)

open Module

def prefixMap (s : A → RatioMark K) (c : A → Space K) (w : Prefix A) (x : Space K) :=
  Natural.B s c w.1 w.2 + (multiply s w.1 w.2).act x

def predecessors {I : Type*} (s : A → RatioMark K) (c : A → Space K)
    (f : I → Prefix A) (S : Set (Space K)) := ⋂ i, prefixMap s c (f i) ⁻¹' S

theorem prefix_dominated (hp : p.Positive) (w : Prefix A) :
    (Natural.image r norm p).map (prefixMap s c w) ≪ Natural.image r norm p := by
  apply Measure.AbsolutelyContinuous.mk
  intro S m null
  have mp : Measurable (prefixMap s c w) :=
    measurable_const.add (multiply s w.1 w.2).continuous.measurable
  rw [Measure.map_apply mp m]
  rw [←measureReal_eq_zero_iff (measure_ne_top _ _),image_real p r norm (m.preimage mp)]
  let E := Natural.code r norm ⁻¹' S
  have eq : Natural.code r norm ⁻¹' (prefixMap s c w ⁻¹' S) = insertWord w ⁻¹' E := by
    ext x
    simp only [Set.mem_preimage,E,inserted_code,prefixMap]
  rw [eq]
  have z : p.law.real E = 0 := by
    rw [show E = Natural.code r norm ⁻¹' S from rfl,←image_real p r norm m,measureReal_def,null]
    rfl
  have known : dependsOnPoint r norm E := by
    intro x y h
    simp only [E,Set.mem_preimage,h]
  by_contra ne
  have pos := lt_of_le_of_ne measureReal_nonneg (Ne.symm ne)
  obtain ⟨b,pb,cut⟩ := prefix_ac p r norm hp w (half_pos pos)
  have small := cut E (m.preimage (Natural.measurable r norm)) known (z.le.trans pb.le)
  exact (not_le.mpr (half_lt_self pos)) small

variable {I : Type*} [Fintype I]

theorem preceding (f : I → Prefix A) {S : Set (Space K)} (m : MeasurableSet S) :
    (Natural.image r norm p).real (predecessors s c f S) =
      p.law.real (pulled f (Natural.code r norm ⁻¹' S)) := by
  have mp (w : Prefix A) : Measurable (prefixMap s c w) :=
    measurable_const.add (multiply s w.1 w.2).continuous.measurable
  have good : MeasurableSet (predecessors s c f S) :=
    MeasurableSet.iInter fun i => m.preimage (mp (f i))
  rw [image_real p r norm good]
  congr 1
  ext x
  simp only [predecessors,pulled,Set.mem_preimage,Set.mem_iInter,inserted_code,prefixMap]

variable [Nonempty I]

theorem predecessors_decay (hp : p.Positive) {D : ℝ}
    (dim : Ball.Exact (Natural.image r norm p) D)
    (gap : imageGap (Natural.image r norm p) s D)
    (centre : Axis K) (f : I → Prefix A)
    (li : LinearIndependent ℝ (fun i => turn s (f i) centre.val))
    (spans : Submodule.span ℝ (Set.range fun i => turn s (f i) centre.val) = plane s centre) :
    ∃ γ ρ : ℝ, 0 < γ ∧ 0 < ρ ∧
      ∀ H : ℝ, 0 < H → ∀ η : ℝ, 0 < η → ∀ᶠ k : ℕ in atTop,
        ∀ u : Axis K, dist u.val centre.val ≤ ρ →
          (Natural.image r norm p).real (predecessors s c f
            (centres (Natural.image r norm p) (project u.val) k H (D-1+γ))) ≤ η := by
  have inv := plane_invariant s centre
  obtain ⟨E,strict,qe⟩ := gap.toGap p r norm _ (plane_ne s centre) inv
  have rank : finrank ℝ (plane s centre) = Fintype.card I := by
    rw [←spans,finrank_span_eq_card li]
  rw [rank] at strict
  obtain ⟨a,b,t,ad,be,dt,slack⟩ := choose_gap I strict
  obtain ⟨rows⟩ := rows_exist li spans
  have full := exact_diffuse p.law (Natural.code r norm) (Natural.measurable r norm) dim ad
  have tran := stable_quotient p r norm hp inv.respects (projection_size _) qe be
  obtain ⟨ρ,pr,decay⟩ := intersection_decay p r norm centre f rows slack full tran
  obtain ⟨e,ge,et⟩ := exists_between dt
  refine ⟨e-(D-1),ρ,sub_pos.mpr ge,pr,?_⟩
  intro H _ η pe
  simp only [show D-1+(e-(D-1)) = e by ring]
  obtain ⟨j,away⟩ := shifted p r norm et H
  apply after_offset j
  filter_upwards [decay _ pe,away] with k hk inc u near
  rw [preceding p r norm f (measurable_centres _ _ (meas_axis u) _ _ _)]
  refine le_trans (measureReal_mono ?_) (hk u near)
  intro x hx
  exact Set.mem_iInter.mpr fun i => inc u (Set.mem_iInter.mp hx i)

end CutOverlaps.Dictionary.Past.Quotient
