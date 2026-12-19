import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Algebra.Order.Ring.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Pointwise asymptotic shift control at a single peak forces isolation
from every other limiting peak. The waiting time may depend on the pair. -/

namespace PeakCoeff

open Filter Topology

theorem isolate {X : Type*} [MetricSpace X]
    {θ : ℝ} (ht : 0 < θ) (hlt : θ < 1) {P : Set X} {v : X}
    (F : ℕ → X → ℝ) (D : ℕ → X → ℝ)
    (peak : ∀ w ∈ P, Tendsto (fun n => F n w) atTop (𝓝 θ))
    (gap : ∀ w ∈ P, w ≠ v → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, D n w ≤ θ + ε)
    (shift : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ w ∈ P, ∀ᶠ n in atTop, F n w ≤ θ * D n w + ε + C * dist v w) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ w ∈ P, w ≠ v → ρ ≤ dist v w := by
  let ε := θ * (1 - θ) / 4
  have he : 0 < ε := div_pos (mul_pos ht (sub_pos.mpr hlt)) (by norm_num)
  obtain ⟨C,hC,h⟩ := shift ε he
  refine ⟨ε / C,div_pos he hC,?_⟩
  intro w hw hv
  have hh := (peak w hw).eventually (lt_mem_nhds (show θ - ε < θ from sub_lt_self _ he))
  obtain ⟨n,hf,hg,hs⟩ := (hh.and ((gap w hw hv ε he).and (h w hw))).exists
  change θ - ε < F n w at hf
  apply (div_le_iff₀ hC).mpr
  have h1 := mul_le_mul_of_nonneg_left hg ht.le
  have h2 : θ * ε ≤ ε := mul_le_of_le_one_left he.le hlt.le
  have h3 : θ * (1-θ) = 4 * ε := by unfold ε; ring
  linarith only [hf,hs,h1,h2,h3]

end PeakCoeff
