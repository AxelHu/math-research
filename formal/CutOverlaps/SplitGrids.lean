import CutOverlaps.SplitScatter

/-! The dispersion can use any finite collection of
partitions and nonnegative weights at every level. This
includes the fixed family of translated dyadic grids. -/

noncomputable section
open Finset
namespace CutOverlaps.Dictionary
open Split

structure Grids {E : Type*} [AddCommMonoid E] [PseudoMetricSpace E]
    (g : Gauge E) (G L : Type*) [Fintype G] where
  closed : ∀ p : Law E, g.valid p → ∀ q : Law E,
    (∀ i, ∃ j, q.value i = p.value j) → g.valid q
  cell : ℤ → G → E → L
  factor : ℤ → G → ℝ
  nn : ∀ h i, 0 ≤ factor h i
  formula : ∀ p : Law E, g.valid p → ∀ h,
    g.d p h = ∑ i, factor h i * Cell.scatter p (cell h i)

namespace Grids

variable {E D G L : Type*} [AddCommMonoid E] [PseudoMetricSpace E] [Fintype G]
    {g : Gauge E} (a : Grids g G L) {p : Law E} (σ : Fin p.size → D)

include a

theorem valid (ok : g.valid p) (t : Tags σ) : g.valid (child p σ t) :=
  a.closed p ok _ (fun i => ⟨atIndex σ t i,rfl⟩)

theorem level (ok : g.valid p) (h : ℤ) :
    ∑ t : Tags σ, mass p σ t * g.d (child p σ t) h ≤ 2 * g.d p h := by
  have form (t : Tags σ) := a.formula _ (a.valid σ ok t) h
  simp_rw [form,a.formula _ ok h,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun i _ => ?_
  simp_rw [mul_left_comm (mass p σ _) (a.factor h i)]
  rw [←mul_sum,mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left (Cell.refined p (a.cell h i) σ) (a.nn h i)

end Grids
end CutOverlaps.Dictionary
