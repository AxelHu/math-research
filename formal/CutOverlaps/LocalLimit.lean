import CutOverlaps.ConditionalRows
import Mathlib.Probability.Martingale.Convergence

/-!
# Local rows converge to the full exterior posterior

The observations and their respective finite value spaces may grow
with the window size. All predictions are centered at the same symbol.
-/

noncomputable section
open MeasureTheory Filter Finset
open scoped Topology ENNReal
namespace CutOverlaps

variable {Ω α : Type*} [Fintype α] {e m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → α}
    {β : ℕ → Type*} {V : ∀ n, Ω → β n}

lemma row_error_limit {ℱ : Filtration ℕ m₀}
    (ex : (⨆ n, ℱ n) = e) {u : ℕ → α → Ω → ℝ}
    (eq : ∀ n, ∀ᵐ x ∂μ, ∀ a, u n a x = μ[letter X a | ℱ n] x) :
    Tendsto (fun n => totalError μ e X (u n)) atTop (𝓝 0) := by
  have each (a : α) : Tendsto (fun n => ∫ x, |μ[letter X a | e] x - u n a x| ∂μ)
      atTop (𝓝 0) := by
    have t := tendsto_eLpNorm_condExp (μ := μ) (ℱ := ℱ) (letter X a)
    rw [ex] at t
    have lim := (ENNReal.tendsto_toReal (a := 0) (by simp)).comp t
    rw [ENNReal.toReal_zero] at lim
    refine lim.congr' (Eventually.of_forall ?_)
    intro n
    let f := μ[letter X a | ℱ n] - μ[letter X a | e]
    have im : Integrable f μ := integrable_condExp.sub integrable_condExp
    change (eLpNorm f 1 μ).toReal = _
    rw [eLpNorm_one_eq_lintegral_enorm, ← integral_norm_eq_lintegral_enorm im.aestronglyMeasurable]
    refine integral_congr_ae ?_
    filter_upwards [eq n] with x hx
    rw [Real.norm_eq_abs, hx a, abs_sub_comm]
    rfl
  simpa only [totalError,sum_const_zero] using
    tendsto_finset_sum (s := (univ : Finset α)) (fun a _ => each a)

lemma local_rows (hx : ∀ a, MeasurableSet {x | X x = a})
    {q : α → ℝ} (hq : IsRow q)
    (sub : ∀ n, cells (V n) ≤ m₀) (mono : Monotone (fun n => cells (V n)))
    (ex : (⨆ n, cells (V n)) = e) :
    ∃ L : ∀ n, β n → α → ℝ, (∀ n v, IsRow (L n v)) ∧
      (∀ᵐ x ∂μ, ∀ a, Tendsto (fun n => L n (V n x) a) atTop (𝓝 (μ[letter X a | e] x))) ∧
      Tendsto (fun n => totalError μ e X (fun a x => L n (V n x) a)) atTop (𝓝 0) := by
  let ℱ : Filtration ℕ m₀ := ⟨_,mono,sub⟩
  have fe : (⨆ n, ℱ n) = e := ex
  choose L valid eq using fun n => rows_of_observation (μ := μ) (sub n) hx hq
  refine ⟨L,valid,?_,row_error_limit (ℱ := ℱ) fe eq⟩
  refine ae_all_iff.mpr fun a => ?_
  have t := tendsto_ae_condExp (μ := μ) (ℱ := ℱ) (letter X a)
  rw [fe] at t
  filter_upwards [ae_all_iff.mpr eq,t] with x ev hx
  exact hx.congr' (Eventually.of_forall fun n => (ev n a).symm)

end CutOverlaps
