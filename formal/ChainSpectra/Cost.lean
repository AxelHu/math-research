import ChainSpectra.Weights
import ChainSpectra.Chains
import ChainSpectra.Persistence
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.Real.Lemmas

/-! Chain costs in the atomic support, with an arbitrary constant
term accounting for diffuse mass. -/

noncomputable section
open Set
namespace ChainSpectra

variable {I : Type*} {w : I → ℝ}

def cost (w : I → ℝ) (c : ℝ) (s : Set I) := c - mass w s

theorem cost_continuous (hw : Summable w) (hp : ∀ i, 0 < w i) (c : ℝ) :
    Continuous (cost w c) := by
  have hx : Summable (fun i => ‖w i‖) := by
    have he : (fun i => ‖w i‖) = w := by
      funext i
      exact (Real.norm_eq_abs _).trans (abs_of_pos (hp i))
    rwa [he]
  exact continuous_const.sub (mass_continuous hx)

theorem cost_anti (hw : Summable w) (hp : ∀ i, 0 < w i) (c : ℝ) :
    StrictAnti (cost w c) := by
  intro s t hst
  obtain ⟨i,hit,his⟩ := Set.not_subset.mp hst.2
  have hm := indicator_le_indicator_of_subset hst.1 (show 0 ≤ w from fun i => (hp i).le)
  have he : s.indicator w i < t.indicator w i := by
    rw [indicator_of_notMem his,indicator_of_mem hit]
    exact hp i
  exact sub_lt_sub_left (Summable.tsum_lt_tsum hm he (hw.indicator s) (hw.indicator t)) c

def spectrum (r : I → I → Prop) (w : I → ℝ) (c : ℝ) :=
  cost w c '' compatible r

theorem spectrum_tower (r : I → I → Prop) (hw : Summable w)
    (hp : ∀ i, 0 < w i) (c : ℝ) (a : Ordinal) :
    tower (spectrum r w c) a = cost w c '' tower (compatible r) a :=
  tower_image (hereditary_compatible r) (closed_compatible r)
    (cost_continuous hw hp c).continuousOn (anti_local ((cost_anti hw hp c).strictAntiOn (compatible r))) a

theorem spectrum_above (r : I → I → Prop) (hw : Summable w)
    (hp : ∀ i, 0 < w i) (c y : ℝ) (a : Ordinal) :
    fromAbove y (tower (spectrum r w c) a) ↔
      ∃ t, IsChain r t ∧ t.Infinite ∧ cost w c t = y := by
  have hk := hereditary_compatible r
  have hc := closed_compatible r
  have hf := (cost_continuous hw hp c).continuousOn (s := compatible r)
  have ha := (cost_anti hw hp c).strictAntiOn (s := compatible r)
  exact (above_tower_iff hk hc hf ha a y).trans (above_iff hk hc hf ha)

theorem spectrum_finite (r : I → I → Prop) (hw : Summable w)
    (hp : ∀ i, 0 < w i) (c : ℝ) :
    closure (cost w c '' {s | IsChain r s ∧ s.Finite}) = spectrum r w c :=
  finite_spectrum (hereditary_compatible r) (closed_compatible r)
    (cost_continuous hw hp c).continuousOn

theorem spectrum_finite_above (r : I → I → Prop) (hw : Summable w)
    (hp : ∀ i, 0 < w i) (c y : ℝ) :
    fromAbove y (cost w c '' {s | IsChain r s ∧ s.Finite}) ↔
      ∃ t, IsChain r t ∧ t.Infinite ∧ cost w c t = y :=
  above_finite_iff (hereditary_compatible r) (closed_compatible r)
    (cost_continuous hw hp c).continuousOn ((cost_anti hw hp c).strictAntiOn _)

theorem spectrum_kernel (r : I → I → Prop) (hw : Summable w)
    (hp : ∀ i, 0 < w i) (c y : ℝ) :
    y ∈ kernel (spectrum r w c) ↔
      ∃ s t, IsChain r t ∧ s ⊆ t ∧ t.Infinite ∧ cost w c s = y :=
  kernel_image_iff (hereditary_compatible r) (closed_compatible r)
    (cost_continuous hw hp c).continuousOn (anti_local ((cost_anti hw hp c).strictAntiOn _))

end ChainSpectra
