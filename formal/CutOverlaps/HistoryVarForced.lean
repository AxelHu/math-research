import CutOverlaps.HistoryVarInvariant

/-! Along a family of independent draws supported on the same
invariant region, the ambient Hausdorff bound supplies the obstruction
at every parameter. This applies without any positivity restriction. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Variation
open Cells Tail Sim Module

variable {A B : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype B] [Nonempty B] {X : Type*} [Monoid X] {n m : ℕ}
    {V U : Submodule ℝ ℂ} {a : A → ℝ} {b : A → ℂ} {q : Frame A}

variable {K : Set ℂ}

def pick (q : Frame A) (g : B → A) : Frame B where
  a := q.a ∘ g
  b := q.b ∘ g
  size i := q.size (g i)
  bound i := q.bound (g i)

theorem Region.iid_upper (c : Region q K) (real : q.real) (μ : Measure A)
    [IsProbabilityMeasure μ] : ∃ V, ENNReal.ofReal ((iid μ).score q.factor q.b V) ≤ dimH K := by
  obtain ⟨P,h⟩ := positive_sample μ
  letI := nonempty_of_isProbabilityMeasure P.mass
  have zone : Region (pick q P.value) K :=
    ⟨c.compact,c.live,fun i => c.maps (P.value i)⟩
  have ok : (Line.bernoulli P.mass).Positive := by
    apply Line.bernoulli_positive
    exact fun i => ENNReal.toReal_pos (P.full i).ne' (measure_ne_top _ _)
  obtain ⟨V,v⟩ := zone.upper (fun i => real (P.value i)) _ ok
  exact ⟨V,by rw [← iid_score h q.factor q.b V];exact v⟩

theorem Region.forced (c : Region q K) (real : q.real) {t : ℝ} (cap : t ≤ 2)
    (low : dimH K < ENNReal.ofReal t)
    {T : Type*} [TopologicalSpace T] [PreconnectedSpace T] (μ : T → Measure A)
    [prob : ∀ x, IsProbabilityMeasure (μ x)] (atoms : ∀ i, Continuous fun x => (μ x).real {i})
    (bot : ∀ x, t ≤ (iid (μ x)).score q.factor q.b ⊥)
    (x y : T) (first : (iid (μ x)).score q.factor q.b V < t) :
    (iid (μ y)).score q.factor q.b V < t := by
  refine Law.constant (fun z => iid (μ z)) cap (fun _ => Law.chi_pos _ real)
    (continuous_clock μ atoms q.factor) (fun _ _ => continuous_window μ atoms _ _)
    bot ?_ x y first
  intro z
  obtain ⟨W,w⟩ := c.iid_upper real (μ z)
  exact ⟨W,lt_of_not_ge (fun ge => (w.trans_lt low).not_ge (ENNReal.ofReal_le_ofReal ge))⟩

end CutOverlaps.History.Sets.Variation
