import CriticalPartners.Affinity
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.Real

/-! Passage from finite prefixes to mutual singularity of actual measures.
The observation of the prefix can be different at each length. -/

noncomputable section

namespace CriticalPartners

open Filter Real Finset MeasureTheory
open scoped Topology

variable {X : Type*} [MeasurableSpace X] {μ ν κ : Measure X}

def PrefixBound {ι : Type*} [Fintype ι] (μ : Measure X) (read : X → ι → Bool)
    (p : ι → ℝ) : Prop :=
  ∀ x, μ {z | read z = x} ≤ ENNReal.ofReal (mass p x)

theorem common_mass_bound {ι : Type*} [Fintype ι] {read : X → ι → Bool}
    {p q : ι → ℝ} (hp : ∀ i, FairRange (p i)) (hq : ∀ i, FairRange (q i))
    (hμ : PrefixBound μ read p) (hν : PrefixBound ν read q) (hk : κ ≤ μ) (hk' : κ ≤ ν) :
    κ Set.univ ≤ ENNReal.ofReal (exp (-separation p q / 8)) := by
  classical
  let B (x : ι → Bool) := {z : X | read z = x}
  have h₀ : Set.univ ⊆ ⋃ x, B x := fun z _ => Set.mem_iUnion.mpr ⟨read z, rfl⟩
  apply (measure_mono h₀).trans
  apply (measure_iUnion_fintype_le κ B).trans
  apply le_trans _ (ENNReal.ofReal_le_ofReal (affinity hp hq))
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sqrt_nonneg _)]
  refine sum_le_sum (fun x _ => ?_)
  rcases le_total (mass p x) (mass q x) with h | h
  · apply ((Measure.le_iff'.mp hk _).trans (hμ x)).trans
    exact ENNReal.ofReal_le_ofReal (le_sqrt_of_sq_le
      (by rw [sq]; exact mul_le_mul_of_nonneg_left h (mass_pos hp x).le))
  · apply ((Measure.le_iff'.mp hk' _).trans (hν x)).trans
    exact ENNReal.ofReal_le_ofReal (le_sqrt_of_sq_le
      (by rw [sq]; exact mul_le_mul_of_nonneg_right h (mass_pos hq x).le))

theorem singular_of_separation {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (read : ∀ n, X → ι n → Bool) {p q : ∀ n, ι n → ℝ}
    (hp : ∀ n i, FairRange (p n i)) (hq : ∀ n i, FairRange (q n i))
    (hμ : ∀ n, PrefixBound μ (read n) (p n)) (hν : ∀ n, PrefixBound ν (read n) (q n))
    (hlim : Tendsto (fun n => separation (p n) (q n)) atTop atTop) :
    μ ⟂ₘ ν := by
  have hneg : Tendsto (fun n => -separation (p n) (q n) / 8) atTop atBot := by
    simp only [div_eq_mul_inv]
    exact (tendsto_neg_atTop_atBot.comp hlim).atBot_mul_const (by norm_num)
  have hexp := ENNReal.tendsto_ofReal (tendsto_exp_atBot.comp hneg)
  rw [ENNReal.ofReal_zero] at hexp
  apply Measure.mutuallySingular_of_disjoint
  intro κ hκ hκ'
  have hzero : κ Set.univ = 0 := le_antisymm (ge_of_tendsto' hexp
    (fun n => common_mass_bound (hp n) (hq n) (hμ n) (hν n) hκ hκ')) bot_le
  rw [Measure.measure_univ_eq_zero.mp hzero]
  exact le_rfl

end CriticalPartners
