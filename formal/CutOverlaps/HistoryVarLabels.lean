import CutOverlaps.HistoryVarExtrema
import CutOverlaps.PlaceSelectBoxFinal

/-! Returning to a prescribed coordinate preserves the entire
entropy partition at each level and on each real quotient. -/

noncomputable section
open Set Filter Topology MeasureTheory MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Variation
open Cells Tail Sim Module

variable {A B : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Fintype B] [Nonempty B] {X : Type*} [Monoid X] {n m : ℕ}
    {V U : Submodule ℝ ℂ} {a : A → ℝ} {b : A → ℂ} {q : Frame A}

open RealMultipliers DistinctPressure.Pressure.Covers
variable {K Ω : Set ℂ} {f : A → ℂ → ℂ} {F : OpenFamily Ω f} {o : ℂ}

open Components

theorem bottom (real : q.real) (n : ℕ) :
    productLabel (onQuotient q.factor q.b ⊥) n = productLabel q.letter n := by
  apply Cells.ext
  intro w
  ext v
  rw [observe,product_eq,affine_eq real]
  have eq (u : Path A) (z : ℂ) : trace q n u z = composeMaps q.map n u z := by
    rw [trace_list,composed_word]
  simp only [Submodule.mem_bot,sub_eq_zero]
  change (∀ z, trace q n v z = trace q n w z) ↔ _
  constructor
  · intro e
    funext z
    obtain ⟨x,rfl⟩ := embed.surjective z
    rw [q.product,q.product,←eq,←eq,e]
  intro e z
  apply embed.injective
  rw [eq,eq,←q.product,←q.product,e]

variable (m : Model Ω f) {B₀ : ℝ} (pos : 0 < B₀)
    (slopes : ∀ i, m.q.factor i = a i) (scales : ∀ i, B₀ • m.q.b i = b i)

include pos slopes scales in
theorem original (F : OpenFamily Ω f) (real : m.q.real) :
    productLabel (onQuotient a b ⊥) = originalLabel f Ω := by
  rw [Curve.labels F m.chart m.eq,scaled_labels a b m pos slopes scales]
  funext n
  exact (bottom real n).trans (m.q.labels m.family.op m.family.conn.nonempty n)

include pos slopes scales in
theorem unscaled : values a b = values m.q.factor m.q.b := by
  have eq (p : Law A) (V : Submodule ℝ ℂ) :
      p.rate (onQuotient a b V) = p.rate (onQuotient m.q.factor m.q.b V) := by
    apply tendsto_nhds_unique (p.limit _)
    apply (p.limit _).congr'
    filter_upwards with n
    rw [Law.cost,Law.cost,scaled_labels a b m pos slopes scales]
    rfl
  have score (p : Law A) : p.score a b = p.score m.q.factor m.q.b := by
    funext V
    rw [Law.score,eq,Law.score,funext slopes]
  unfold values
  simp_rw [score]

end CutOverlaps.History.Sets.Variation
