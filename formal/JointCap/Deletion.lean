import Mathlib.MeasureTheory.Measure.Regular
import JointCap.Threshold

noncomputable section

open MeasureTheory Real Filter Topology
open scoped ENNReal

namespace JointCap

variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

open scoped Classical

variable [MeasurableSpace V] {μ : Measure V} {K : Set (V →L[ℝ] Y)}
  {X : Set V} {η T q v ρ : ℝ}

variable [BorelSpace V] [IsFiniteMeasure μ]

namespace Test

omit [NormedSpace ℝ V]

theorem compact_cut (f : Test V) (hX : IsCompact X)
    (hpos : ∀ᵐ x ∂μ, 0 < f.val x)
    (hn : Integrable (fun x => f.val x ^ (1 - q)) μ) (hq : 1 < q) (z : ℝ) :
    ∃ E : Set V, E ⊆ f.kept X z ∧ IsCompact E ∧
      μ.real (X \ E) ≤ ((∫ x, f.val x ^ (1 - q) ∂μ) + 1) * exp (-(q - 1) * z) := by
  let S := f.kept X z
  have hs := f.measurable_kept hX.measurableSet z
  let ε := exp (-(q - 1) * z)
  have hp : 0 < ε := exp_pos _
  obtain ⟨E, hE, hc, hd⟩ := hs.exists_isClosed_diff_lt (measure_ne_top μ S)
    (ENNReal.ofReal_pos.mpr hp).ne'
  refine ⟨E, hE, hX.of_isClosed_subset hc (fun _ hx => (hE hx).1), ?_⟩
  have hd' : μ.real (S \ E) ≤ ε :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hd.le).trans_eq (ENNReal.toReal_ofReal hp.le)
  have hi : X \ E ⊆ (X \ S) ∪ (S \ E) := by
    intro x hx
    by_cases hx' : x ∈ S
    · exact Or.inr ⟨hx', hx.2⟩
    · exact Or.inl ⟨hx.1, hx'⟩
  rw [add_mul, one_mul]
  exact (measureReal_mono hi).trans <| (measureReal_union_le _ _).trans <|
    add_le_add (f.tail_bound hX.measurableSet hpos hn hq z) hd'

theorem nested_cuts (f : Test V) (hX : IsCompact X)
    (hpos : ∀ᵐ x ∂μ, 0 < f.val x)
    (hn : Integrable (fun x => f.val x ^ (1 - q)) μ) (hq : 1 < q) :
    ∃ E : ℕ → Set V, Monotone E ∧ ∀ j : ℕ, E j ⊆ f.kept X j ∧ IsCompact (E j) ∧
      μ.real (X \ E j) ≤ ((∫ x, f.val x ^ (1 - q) ∂μ) + 1) * exp (-(q - 1) * j) := by
  choose S hS hc hd using fun j : ℕ => f.compact_cut hX hpos hn hq j
  refine ⟨fun j => ⋃ i ≤ j, S i, ?_, ?_⟩
  · intro j k hj
    exact Set.iUnion₂_mono' fun i hi => ⟨i, hi.trans hj, Set.Subset.rfl⟩
  intro j
  refine ⟨Set.iUnion₂_subset fun i hi => (hS i).trans (f.mono_kept (by exact_mod_cast hi)),
    (Set.finite_Iic j).isCompact_biUnion (fun i _ => hc i), ?_⟩
  have hj : S j ⊆ ⋃ i ≤ j, S i := Set.subset_iUnion₂_of_subset j le_rfl Set.Subset.rfl
  exact (measureReal_mono (Set.diff_subset_diff_right hj)).trans (hd j)

end Test

/-- Compact deletion on the original source. All thresholds are nested, and
at each threshold the same compact set works for all near observations. -/
theorem OneMeasure.compact_deletion {C : ℝ} (h : OneMeasure μ K X η q v C)
    (hX : IsCompact X) (hq : 1 < q) :
    ∃ D > 0, ∃ E : ℕ → Set V, Monotone E ∧ ∀ j : ℕ, E j ⊆ X ∧ IsCompact (E j) ∧
      μ.real (X \ E j) ≤ D * exp (-(q - 1) * j) ∧
      ∀ P ∈ K, ∀ (F : V → Y) (y : Y) (r : ℝ), 0 < r → Near X P F η →
        μ.real (E j ∩ Tube X F y r) ≤ exp j * (C * r ^ v) := by
  obtain ⟨f, _, rfl, _, _, _, hpos, hn, _, _, ht⟩ := h
  obtain ⟨E, he, ha⟩ := f.nested_cuts hX hpos hn hq
  have hp : 0 ≤ ∫ x, f.val x ^ (1 - q) ∂μ :=
    integral_nonneg fun x => Real.rpow_nonneg (f.nonneg x) _
  refine ⟨_ + 1, add_pos_of_nonneg_of_pos hp zero_lt_one, E, he, ?_⟩
  intro j
  obtain ⟨hs, hc, hd⟩ := ha j
  refine ⟨fun _ hx => (hs hx).1, hc, hd, ?_⟩
  intro P hP F y r hr hf
  have hb := ht P hP F y r hr hf
  rw [f.law_real] at hb
  exact (f.kept_bound hc.measurableSet hs (hf.compact_tube hX y r).measurableSet).trans
    (mul_le_mul_of_nonneg_left hb (exp_pos _).le)
end JointCap
