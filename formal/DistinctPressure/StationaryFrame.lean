import DistinctPressure.StationaryFamily
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section

open Module MeasureTheory Filter Set
open scoped Topology

/-! Continuous finite frames produce measurable and bounded intersection
dimension tests in an arbitrary real normed space. -/

namespace DistinctPressure

variable {V J Ω : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem finrank_frame_le [Fintype J] (f : J → V) :
    finrank ℝ (Submodule.span ℝ (range f)) ≤ Fintype.card J := by
  obtain ⟨κ, a, ha, hs, hl⟩ := exists_linearIndependent' ℝ f
  letI := Fintype.ofInjective a ha
  rw [← hs, finrank_span_eq_card hl]
  exact Fintype.card_le_of_injective a ha

variable [Finite J] [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]

theorem measurable_finrank_frame {F : Ω → J → V} (hc : Continuous F) :
    Measurable fun ω => finrank ℝ (Submodule.span ℝ (range (F ω))) := by
  classical
  apply measurable_of_Ici
  intro n
  apply IsOpen.measurableSet
  rw [isOpen_iff_eventually]
  intro ω hω
  change n ≤ finrank ℝ (Submodule.span ℝ (range (F ω))) at hω
  obtain ⟨κ, a, ha, hs, hl⟩ := exists_linearIndependent' ℝ (F ω)
  letI : Finite κ := Finite.of_injective a ha
  letI := Fintype.ofFinite κ
  rw [← hs, finrank_span_eq_card hl] at hω
  have hcomp : Continuous (fun x => F x ∘ a) :=
    continuous_pi (fun i => (continuous_apply (a i)).comp hc)
  filter_upwards [(hcomp.tendsto ω).eventually hl.eventually] with y hy
  change n ≤ finrank ℝ (Submodule.span ℝ (range (F y)))
  have hf : FiniteDimensional ℝ (Submodule.span ℝ (range (F y))) :=
    FiniteDimensional.span_of_finite _ (finite_range _)
  have hle := Submodule.finrank_mono
    (Submodule.span_mono (R := ℝ) (range_comp_subset_range a (F y)))
  rw [finrank_span_eq_card hy] at hle
  exact hω.trans hle

private theorem measurable_real_finrank {F : Ω → J → V} (hc : Continuous F) :
    Measurable fun ω => (finrank ℝ (Submodule.span ℝ (range (F ω))) : ℝ) :=
  (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_finrank_frame hc)

theorem measurable_intersectionRank_frame {F : Ω → J → V} (hc : Continuous F)
    (E : Submodule ℝ V) (hE : FiniteDimensional ℝ E) :
    Measurable fun ω => intersectionRank E (Submodule.span ℝ (range (F ω))) := by
  let b := E.subtype ∘ (finBasis ℝ E)
  have hspan : Submodule.span ℝ (range b) = E := by
    unfold b
    rw [range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  let G := fun ω => Sum.elim b (F ω)
  have hg : Continuous G := by
    apply continuous_pi
    rintro (i|j)
    · exact continuous_const
    · exact (continuous_apply j).comp hc
  have heq (ω) : Submodule.span ℝ (range (G ω)) = E ⊔ Submodule.span ℝ (range (F ω)) := by
    have hv : range (G ω) = range b ∪ range (F ω) := by
      ext x
      constructor
      · rintro ⟨i|j, rfl⟩
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr ⟨j, rfl⟩
      · rintro (⟨i, rfl⟩|⟨j, rfl⟩)
        · exact ⟨Sum.inl i, rfl⟩
        · exact ⟨Sum.inr j, rfl⟩
    rw [hv, Submodule.span_union, hspan]
  convert ((measurable_const (a := (finrank ℝ E : ℝ))).add
    (measurable_real_finrank hc) |>.sub (measurable_real_finrank hg)) using 1
  funext ω
  symm
  have hf : FiniteDimensional ℝ (Submodule.span ℝ (range (F ω))) :=
    FiniteDimensional.span_of_finite _ (finite_range _)
  have hd := Submodule.finrank_sup_add_finrank_inf_eq E (Submodule.span ℝ (range (F ω)))
  change (finrank ℝ E : ℝ) + finrank ℝ (Submodule.span ℝ (range (F ω))) -
    finrank ℝ (Submodule.span ℝ (range (G ω))) = _
  rw [heq]
  apply sub_eq_iff_eq_add.mpr
  unfold intersectionRank
  exact_mod_cast hd.symm.trans (Nat.add_comm _ _)

theorem integrable_intersectionRank_frame {F : Ω → J → V} (hc : Continuous F)
    (μ : Measure Ω) [IsFiniteMeasure μ] (E : Submodule ℝ V) (hE : FiniteDimensional ℝ E) :
    Integrable (fun ω => intersectionRank E (Submodule.span ℝ (range (F ω)))) μ := by
  apply Integrable.of_bound (measurable_intersectionRank_frame hc E hE).aestronglyMeasurable
    (finrank ℝ E)
  apply Eventually.of_forall
  intro ω
  unfold intersectionRank
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast Submodule.finrank_mono inf_le_left

end DistinctPressure
