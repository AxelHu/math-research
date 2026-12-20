import SliceOscillations.Scalars.Phase

/-! Appending any word to an occupied prefix gives a candidate residual.
An actual descendant must be such a candidate. Multiplicity is retained. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Scalars.Descendants

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation GPRecurrentDensity
open Rotation Branches

local instance period_pos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

open Transfer.Affine Atoms Bounds

def projectWord {k : ℕ} (w : Word k) : Space → ℝ := Prod.snd ∘ takeWord w

theorem continuous {k : ℕ} (w : Word k) : Continuous (projectWord w) :=
  continuous_snd.comp (continuous_word w)

def extend (k : ℕ) (μ : FiniteMeasure Space) : FiniteMeasure ℝ :=
  ((125 / 169 : ℝ)^k).toNNReal • ∑ w : Word k, μ.map (projectWord w)

theorem weak (k : ℕ) {μ : FiniteMeasure Space} {f : ℕ → FiniteMeasure Space}
    (h : Tendsto f Weak.along (𝓝 μ)) :
    Tendsto (fun n => extend k (f n)) Weak.along (𝓝 (extend k μ)) := by
  unfold extend
  refine tendsto_const_nhds.smul (tendsto_finset_sum _ fun w _ => ?_)
  exact FiniteMeasure.tendsto_map_of_tendsto_of_continuous _ _ h (continuous w)

theorem evaluate (k : ℕ) (μ : FiniteMeasure Space) {A : Set ℝ} (m : MeasurableSet A) :
    (extend k μ : Measure ℝ) A = ENNReal.ofReal ((125/169:ℝ)^k) *
      ∑ w : Word k, (μ : Measure Space) (projectWord w ⁻¹' A) := by
  simp only [extend,FiniteMeasure.toMeasure_smul,FiniteMeasure.toMeasure_sum,
    FiniteMeasure.toMeasure_map,Measure.smul_apply,ENNReal.smul_def,smul_eq_mul,
    Measure.finset_sum_apply,Measure.map_apply (continuous _).measurable m]
  rfl

theorem discard (z : Space) (n k : ℕ) {A : Set ℝ} (m : MeasurableSet A) :
    (∑ a ∈ hit (e z.1) z.2 univ (n+k), dirac (takeWord a z) (Prod.snd ⁻¹' A)) ≤
      ∑ w ∈ hit (e z.1) z.2 univ n, ∑ u : Word k, dirac (takeWord w z) (projectWord u ⁻¹' A) := by
  classical
  have expand {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset ι) (f : ι → ℝ≥0∞) :
      ∑ i ∈ S, f i = ∑ i : ι, if i ∈ S then f i else 0 := by
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
  rw [expand,expand (hit _ _ _ n),
    ← Equiv.sum_comp (Fin.appendEquiv (α := Letter) n k),Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun w _ => ?_
  have app (u : Word k) : Fin.appendEquiv (α := Letter) n k (w,u) = Fin.append w u := rfl
  simp_rw [app]
  by_cases p : w ∈ hit (e z.1) z.2 univ n
  · rw [if_pos p]
    refine Finset.sum_le_sum fun u _ => ?_
    split
    · rw [Transfer.Affine.append,Measure.dirac_apply' _ (measurable_snd m),
        Measure.dirac_apply' _ ((continuous _).measurable m)]
      simp only [indicator,mem_preimage,projectWord,comp_apply,Pi.one_apply,le_refl]
    exact bot_le
  rw [if_neg p]
  refine le_of_eq (Finset.sum_eq_zero fun u _ => if_neg fun q => ?_)
  exact p (hit_split q).1

theorem upper (z : Space) (n k : ℕ) :
    output (cloud z (n+k)) ≤ (extend k (cloud z n) : Measure ℝ) := by
  refine Measure.le_iff.mpr fun A m => ?_
  rw [output,Measure.map_apply measurable_snd m,Atoms.formula,evaluate k _ m]
  simp_rw [Atoms.formula]
  rw [← Finset.mul_sum,← mul_assoc,Finset.sum_comm]
  have c : cost z (n+k) = (125/169:ℝ)^k * cost z n := by
    unfold cost
    rw [pow_add]
    ring
  rw [c,ENNReal.ofReal_mul (by positivity)]
  exact mul_le_mul_right (discard z n k m) _

end SliceOscillations.Scalars.Descendants
