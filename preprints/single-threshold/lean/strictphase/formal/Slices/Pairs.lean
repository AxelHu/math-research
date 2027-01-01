import Slices.Prefixes

/-! # A pair count from the sum of cylinder energies -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Slices
open FlagRecovery.Barrier Heights

section Diagonal

open RowWalk
variable {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {ω τ : ℕ → L} {n : ℕ} {w : Word L n}

omit [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] in
lemma first (h : ω ≠ τ) : ∃ (n : ℕ) (w : Word L n), ω ∈ box w ∧ τ ∈ box w ∧ ω n ≠ τ n := by
  have hu : ∃ n : ℕ, ω n ≠ τ n := Function.ne_iff.mp h
  let n := Nat.find hu
  refine ⟨n,Escape.initial n ω,show Escape.initial n ω = _ from rfl,?_,Nat.find_spec hu⟩
  change Escape.initial n τ = _
  funext i
  exact (not_not.mp (Nat.find_min hu i.isLt)).symm

lemma distinct (σ : Measure (ℕ → L)) [IsFiniteMeasure σ] [NoAtoms σ] :
    ∀ᵐ z ∂σ.prod σ, z.1 ≠ z.2 := by
  rw [ae_iff]
  have hh : {z : (ℕ → L) × (ℕ → L) | ¬ z.1 ≠ z.2} = diagonal _ := by
    ext z
    simp [Set.diagonal]
  have hd : MeasurableSet (diagonal (ℕ → L)) := by
    have eq : diagonal (ℕ → L) = ⋂ n : ℕ, {z : (ℕ → L) × (ℕ → L) | z.1 n = z.2 n} := by
      ext z
      simp [Set.diagonal,funext_iff]
    rw [eq]
    apply MeasurableSet.iInter
    intro n
    exact measurableSet_eq_fun ((measurable_pi_apply n).comp measurable_fst)
      ((measurable_pi_apply n).comp measurable_snd)
  rw [hh,Measure.prod_apply hd]
  have eq (x : ℕ → L) : Prod.mk x ⁻¹' diagonal (ℕ → L) = {x} := by
    ext y
    simp [Set.diagonal,eq_comm]
  simp only [eq,measure_singleton,lintegral_zero]

def layer (a : {n : ℕ} → Word L n → ℝ≥0∞) (n : ℕ) (z : (ℕ → L) × (ℕ → L)) :=
  ∑ w : Word L n, (box w ×ˢ box w).indicator (fun _ ↦ a w) z

lemma layer_meas (a : {n : ℕ} → Word L n → ℝ≥0∞) (n : ℕ) : Measurable (layer a n) :=
  Finset.measurable_fun_sum _ fun w _ ↦
    measurable_const.indicator ((box_meas w).prod (box_meas w))

lemma layer_integral (a : {n : ℕ} → Word L n → ℝ≥0∞) (σ : Measure (ℕ → L))
    [IsFiniteMeasure σ] (n : ℕ) :
    (∫⁻ z, layer a n z ∂σ.prod σ) = ∑ w : Word L n, a w * σ (box w)^2 := by
  have hh (w : Word L n) := (box_meas w).prod (box_meas w)
  unfold layer
  rw [lintegral_finset_sum _ (fun w _ ↦ measurable_const.indicator (hh w))]
  exact Finset.sum_congr rfl (fun w _ ↦ by rw [lintegral_indicator_const (hh w),Measure.prod_prod,pow_two])

end Diagonal

section Charging

open RowWalk
variable {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {ω τ : ℕ → L} {n : ℕ} {w : Word L n}

variable (σ : Measure (ℕ → L)) [IsFiniteMeasure σ]

theorem charge_pairs [NoAtoms σ] (f : (ℕ → L) × (ℕ → L) → ℝ≥0∞)
    (a : {n : ℕ} → Word L n → ℝ≥0∞)
    (h : ∀ {n} {w : Word L n} {ω τ : ℕ → L},
      ω ∈ box w → τ ∈ box w → ω n ≠ τ n → f (ω,τ) ≤ a w) :
    (∫⁻ z, f z ∂σ.prod σ) ≤ ∑' n, ∑ w : Word L n, a w * σ (box w)^2 := by
  have hu : ∀ᵐ z ∂σ.prod σ, f z ≤ ∑' n, layer a n z := by
    filter_upwards [distinct σ] with z hz
    obtain ⟨n,w,h₁,h₂,h₃⟩ := first hz
    refine (h h₁ h₂ h₃).trans (le_trans ?_ (ENNReal.le_tsum (f := fun k ↦ layer a k z) n))
    unfold layer
    refine (le_of_eq ?_).trans (Finset.single_le_sum (fun _ _ ↦ bot_le) (Finset.mem_univ w))
    exact (Set.indicator_of_mem (show z ∈ box w ×ˢ box w from ⟨h₁,h₂⟩) (fun _ ↦ a w)).symm
  refine (lintegral_mono_ae hu).trans_eq ?_
  rw [lintegral_tsum (fun n ↦ (layer_meas a n).aemeasurable)]
  simp only [layer_integral]

theorem charge_energy [NoAtoms σ] (f : (ℕ → L) × (ℕ → L) → ℝ≥0∞)
    {C : ℝ≥0∞} (J : {n : ℕ} → Word L n → ℝ)
    (hj : ∀ {n} (w : Word L n), 0 < J w) (hs : Summable (depthCost J σ))
    (h : ∀ {n} {w : Word L n} {ω τ : ℕ → L},
      ω ∈ box w → τ ∈ box w → ω n ≠ τ n → f (ω,τ) ≤ C * ENNReal.ofReal (J w)⁻¹) :
    (∫⁻ z, f z ∂σ.prod σ) ≤ C * ENNReal.ofReal (∑' n, depthCost J σ n) := by
  have hn {n} (w : Word L n) : 0 ≤ σ.real (box w)^2 / J w :=
    div_nonneg (sq_nonneg _) (hj w).le
  refine (charge_pairs σ f (fun w ↦ C * ENNReal.ofReal (J w)⁻¹) h).trans_eq ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (f := depthCost J σ) (fun n ↦ Finset.sum_nonneg (fun w _ ↦ hn w)) hs,
    ← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro n
  rw [depthCost,ENNReal.ofReal_sum_of_nonneg (fun w _ ↦ hn w),Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro w _
  rw [ENNReal.ofReal_div_of_pos (hj w),ENNReal.ofReal_inv_of_pos (hj w),
    ENNReal.ofReal_pow measureReal_nonneg,Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _),
    div_eq_mul_inv]
  ac_rfl

end Charging

end Slices
end
