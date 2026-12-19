import Mathlib.Probability.Martingale.Convergence
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-! Nested dyadic vector observations generate the complete exact
observation sigma-algebra. This is an exact measurable statement,
including vectors on cell boundaries. -/
noncomputable section
namespace MultiplicativeConvolutions.DyadicObservationFiltration

open Filter Set MeasureTheory Topology
open scoped ProbabilityTheory

variable {X I : Type*} [MeasurableSpace X]

def grid (U : X→I→ℝ) (n : ℕ) (x : X) : I→ℤ :=
  fun i=>⌊(2:ℝ)^n*U x i⌋

theorem measurable_grid (U : X→I→ℝ) (hU : Measurable U) (n : ℕ) :
    Measurable (grid U n) :=
  measurable_pi_lambda _ fun i=>Int.measurable_floor.comp <|
    measurable_const.mul ((measurable_pi_apply i).comp hU)

omit [MeasurableSpace X] in
theorem grid_step (U : X→I→ℝ) (n : ℕ) :
    grid U n=(fun q : I→ℤ=>fun i=>q i/2) ∘ grid U (n+1) := by
  funext x i
  unfold grid
  change ⌊(2:ℝ)^n*U x i⌋=⌊(2:ℝ)^(n+1)*U x i⌋/2
  rw [←show ⌊((2:ℝ)^(n+1)*U x i)/(2:ℕ)⌋=⌊(2:ℝ)^(n+1)*U x i⌋/2 by
    exact_mod_cast Int.floor_div_natCast ((2:ℝ)^(n+1)*U x i) 2]
  congr 1
  rw [pow_succ]
  push_cast
  ring

abbrev gridSigma (U : X→I→ℝ) (n : ℕ) : MeasurableSpace X :=
  MeasurableSpace.comap (grid U n) inferInstance

omit [MeasurableSpace X] in
theorem gridSigma_mono (U : X→I→ℝ) : Monotone (gridSigma U) := by
  refine monotone_nat_of_le_succ fun n=>?_
  have h1 : Measurable[gridSigma U (n+1)] (grid U (n+1)) :=
    Measurable.of_comap_le le_rfl
  have hh : Measurable (fun q : I→ℤ=>fun i=>q i/2) :=
    measurable_pi_lambda _ fun i=>(measurable_of_countable (fun a : ℤ=>a/2)).comp (measurable_pi_apply i)
  have h0 : Measurable[gridSigma U (n+1)] (grid U n) := by
    rw [grid_step]
    exact hh.comp h1
  exact h0.comap_le

def filtration (U : X→I→ℝ) (hU : Measurable U) :
    Filtration ℕ (inferInstance : MeasurableSpace X) where
  seq := gridSigma U
  mono' := gridSigma_mono U
  le' n := (measurable_grid U hU n).comap_le

theorem floor_reconstruct_tendsto (v : ℝ) :
    Tendsto (fun n : ℕ=>(⌊(2:ℝ)^n*v⌋:ℝ)/(2:ℝ)^n) atTop (𝓝 v) := by
  have hD : Tendsto (fun n : ℕ=>(1:ℝ)/(2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  have hL : Tendsto (fun n : ℕ=>v-1/(2:ℝ)^n) atTop (𝓝 v) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hD
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le hL tendsto_const_nhds
  · intro n
    rw [le_div_iff₀ (by positivity),sub_mul,div_mul_cancel₀ _ (by positivity)]
    linarith only [Int.lt_floor_add_one ((2:ℝ)^n*v)]
  · intro n
    rw [div_le_iff₀ (by positivity),mul_comm v]
    exact Int.floor_le _

omit [MeasurableSpace X] in
theorem gridSigma_sup (U : X→I→ℝ) :
    (⨆ n,gridSigma U n)=MeasurableSpace.comap U inferInstance := by
  apply le_antisymm
  · apply iSup_le
    intro n
    have h : Measurable[MeasurableSpace.comap U inferInstance] U := Measurable.of_comap_le le_rfl
    exact (@measurable_grid X I (MeasurableSpace.comap U inferInstance) U h n).comap_le
  · have h : Measurable[⨆ n,gridSigma U n] U := by
      refine @measurable_pi_lambda X I (fun _=>ℝ) (⨆ n,gridSigma U n) _ U (fun i=>?_)
      let f (n : ℕ) (x : X) := (grid U n x i:ℝ)/(2:ℝ)^n
      have hf (n : ℕ) : Measurable[⨆ n,gridSigma U n] (f n) := by
        have hGrid : Measurable[⨆ n,gridSigma U n] (grid U n) :=
          Measurable.of_comap_le (le_iSup (gridSigma U) n)
        have hCast : Measurable (fun a : ℤ=>(a:ℝ)) := measurable_of_countable _
        exact (hCast.comp ((measurable_pi_apply i).comp hGrid)).div_const _
      letI : MeasurableSpace X := ⨆ n,gridSigma U n
      apply measurable_of_tendsto_metrizable hf
      apply tendsto_pi_nhds.mpr
      intro x
      exact floor_reconstruct_tendsto (U x i)
    exact h.comap_le

theorem dyadic_conditional_expectation_tendsto (Q : Measure X) [IsProbabilityMeasure Q]
    (U : X→I→ℝ) (hU : Measurable U) (f : X→ℝ) :
    ∀ᵐ x ∂Q,Tendsto (fun n=>(Q[f|gridSigma U n]) x) atTop
      (𝓝 ((Q[f|MeasurableSpace.comap U inferInstance]) x)) := by
  rw [←gridSigma_sup U]
  exact MeasureTheory.tendsto_ae_condExp (ℱ:=filtration U hU) (μ:=Q) f

end MultiplicativeConvolutions.DyadicObservationFiltration
