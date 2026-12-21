import CutOverlaps.LagCharge

/-! A finite exceptional set may depend on the path, on
the sampled starts and on further randomness. No common
finite range of integer levels is required. -/

noncomputable section
open MeasureTheory MobiusOverlaps.Cuts
namespace CutOverlaps.Lags

variable {A X Ω : Type*} [MeasurableSpace A] [MeasurableSpace X]

structure Experiment (p : Process A) (Ω X : Type*) [MeasurableSpace X] where
  law : Ω → Measure X
  prob : ∀ u, IsProbabilityMeasure (law u)
  path : Ω → X → Path A
  source : ∀ u, MeasurePreserving (path u) (law u) p.law
  levels : Ω → X → Finset ℤ
  fibers : ∀ u T, MeasurableSet {x | levels u x = T}
  finite : ∀ u, Integrable (fun x => ((levels u x).card:ℝ)) (law u)

namespace Profile
variable [MeasurableSingletonClass A] [Finite A] {n : ℕ}
    (b : Profile A n) (τ : A → ℝ)

theorem row_measurable (i : ℕ) (t : ℤ) :
    Measurable (fun x => b.row τ x i t) := by
  let f (v : Word A n × ℤ) := b.weight v.1 (t-v.2)
  exact (measurable_of_countable f).comp ((measurable_block i n).prodMk (measurable_tick τ i))

theorem score_measurable (S : Finset ℕ) {path : X → Path A} {E : X → Finset ℤ}
    (source : Measurable path) (fibers : ∀ T, MeasurableSet {x | E x = T}) :
    Measurable (fun x => score (b.row τ (path x)) S (E x)) := by
  have fixed (T : Finset ℤ) : Measurable (fun x => score (b.row τ (path x)) S T) :=
    Finset.measurable_fun_sum _ fun t _ => Finset.measurable_fun_sum _ fun i _ =>
      (b.row_measurable τ i t).comp source
  intro U hU
  have eq : (fun x => score (b.row τ (path x)) S (E x)) ⁻¹' U =
      ⋃ T : Finset ℤ, {x | E x = T} ∩ (fun x => score (b.row τ (path x)) S T) ⁻¹' U := by
    ext x
    simp only [Set.mem_preimage,Set.mem_iUnion,Set.mem_inter_iff,Set.mem_setOf_eq]
    exact ⟨fun h => ⟨_,rfl,h⟩,by rintro ⟨_,rfl,h⟩; exact h⟩
  rw [eq]
  exact MeasurableSet.iUnion fun T => (fibers T).inter (fixed T hU)

omit [MeasurableSpace A] [MeasurableSingletonClass A] [Finite A] in
theorem score_bounds (S : Finset ℕ) (x : Path A) (T : Finset ℤ) :
    0 ≤ score (b.row τ x) S T ∧ score (b.row τ x) S T ≤ (S.card:ℝ)*n := by
  refine ⟨Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => b.nn _ _)),?_⟩
  rw [score,Finset.sum_comm]
  refine le_trans (b := ∑ _ ∈ S, (n:ℝ)) (Finset.sum_le_sum ?_) (by simp)
  exact fun _ _ => b.translated _ _ _

end Profile
end CutOverlaps.Lags
