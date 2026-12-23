import CutOverlaps.HistorySetsUpper
import CutOverlaps.HistorySetsDetection

/-! Domain-level facts for any finite family, including the cases
in which the final answer needs projections. -/

noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical Pointwise
namespace CutOverlaps.History.Sets
open DistinctPressure.Pressure DistinctPressure.Pressure.Covers
open Metric
open scoped ENNReal NNReal
variable {A : Type*} {f : A → ℂ → ℂ} {Ω K : Set ℂ} {o x y : ℂ} {n m : ℕ}
    {a b : Function.End Ω}


variable [Fintype A] [Nonempty A] {F : OpenFamily Ω f} {s t : ℝ}

theorem domain (F : OpenFamily Ω f) (ho : o ∈ Ω) :
    let K := attractor f o
    IsCompact K ∧ K.Infinite ∧ K ⊆ Ω ∧ K = ⋃ i, f i '' K ∧
    (∀ x ∈ Ω, ∀ w, Tendsto (fun n => Components.composeMaps f n w x) atTop
      (𝓝 (codingPoint f o w))) ∧
    (∀ m n, ∀ a ∈ level F m, ∀ b ∈ level F n, EqOn (act a) (act b) K ↔ a = b) ∧
    (∀ s : ℝ, 0 ≤ s →
      Tendsto (fun n : ℕ => DistinctPressure.Pressure.bits (Z K F s n) / n)
        atTop (𝓝 (pressure K F s))) ∧
    (∃! s : ℝ, 0 ≤ s ∧ pressure K F s = 0) ∧
    (∀ s : ℝ, 0 ≤ s → pressure K F s = 0 → upperBox K ≤ ENNReal.ofReal s ∧
      ∀ t > s, Summable (Z K F t) ∧ Uniform K t) := by
  let c := core F ho
  refine ⟨c.compact,c.infinite,c.sub,invariant F ho,?_,
    fun _ _ _ ha _ hb => c.detects ha hb,fun _ hs => c.limit hs,c.root,?_⟩
  · intro x hx w
    rw [independent F ho hx w]
    exact converges F hx w
  exact fun _ hs zero => ⟨c.upper hs zero,fun _ ht => ⟨c.series hs zero ht,c.uniform hs zero ht⟩⟩

end CutOverlaps.History.Sets
