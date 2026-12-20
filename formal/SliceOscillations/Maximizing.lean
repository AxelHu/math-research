import SliceOscillations.Relative

/-! Any sequence attaining the total upper limit captures the conditional
law in all continuity windows simultaneously. No further subsequence is
chosen after a window has been specified. -/

noncomputable section
set_option maxHeartbeats 930000
namespace SliceOscillations.Maximizing

open Set Function Filter Topology Metric MeasureTheory Measure GaussianPins
open scoped NNReal ENNReal
open ConditionalPowers GPWords GPMassEstimate OriginalSharpGP GPProjectedCylinders
open GPConditionalSupport GPScalarSlices OriginalGPDarkLaw GPBranchCount
open GPCountBudget GPCountOscillation

open Relative

variable {v : Circle} {y : ℝ} {M : ℝ≥0∞}

theorem attain (law : Law v y M) (pos : 0 < M) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ Tendsto (fun j => budget v (i j) y) atTop (𝓝 M) := by
  let a := fun n => budget v n y
  have top : limsup a atTop = M := law.mass
  obtain ⟨b,_,below,lim⟩ := exists_seq_strictMono_tendsto' pos
  have h (n m : ℕ) : ∃ k ≥ m, b n < a k :=
    frequently_atTop.mp ((frequently_lt_of_lt_limsup) ((below n).2.trans_eq top.symm)) m
  choose g ge lt using h
  let i : ℕ → ℕ := Nat.rec (g 0 0) (fun n k => g (n+1) (k+1))
  have strict : StrictMono i := strictMono_nat_of_lt_succ fun n => ge (n+1) (i n+1)
  have cmp (n : ℕ) : b n < a (i n) := by
    cases n with
    | zero => exact lt 0 0
    | succ n => exact lt (n+1) (i n+1)
  refine ⟨i,strict,tendsto_of_le_liminf_of_limsup_le ?_ ?_⟩
  · exact lim.liminf_eq.ge.trans (liminf_le_liminf (Eventually.of_forall fun n => (cmp n).le))
  exact (limsup_le_limsup_of_le (u := a) strict.tendsto_atTop).trans_eq top

theorem lower (law : Law v y M) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    (ht : Tendsto (fun j => budget v (i j) y) atTop (𝓝 M)) (U : Set ℂ) :
    M * κ v y (core (slice v y) U) ≤
      liminf (fun j => localBudget v U (i j) y) atTop := by
  by_contra! lt
  obtain ⟨b,hb,sm⟩ := exists_between lt
  have often := (frequently_lt_of_liminf_lt) hb
  have split : ∃ᶠ j in atTop, budget v (i j) y ≤ b + localBudget v Uᶜ (i j) y :=
    often.mono fun j h => (Relative.split v y U (i j)).trans (add_le_add h.le le_rfl)
  have h := (liminf_le_limsup_of_frequently_le split).trans
    (UpperLimits.add (fun _ => b) (fun j => localBudget v Uᶜ (i j) y))
  rw [ht.liminf_eq,limsup_const] at h
  have comp : limsup (fun j => localBudget v Uᶜ (i j) y) atTop ≤ high v y Uᶜ :=
    limsup_le_limsup_of_le (u := fun n => localBudget v Uᶜ n y) hi
  have bound := h.trans (add_le_add le_rfl (comp.trans (law_upper law Uᶜ)))
  apply sm.not_ge
  refine (ENNReal.add_le_add_iff_right
    (ENNReal.mul_ne_top law.finite (measure_ne_top (κ v y) (closure (slice v y ∩ Uᶜ))))).mp ?_
  rw [core,add_comm,WindowDensity.complement _ _ isClosed_closure.measurableSet]
  exact bound

theorem simultaneous (law : Law v y M) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    (ht : Tendsto (fun j => budget v (i j) y) atTop (𝓝 M))
    {U : Set ℂ} (null : κ v y (edge (slice v y) U) = 0) :
    Tendsto (fun j => localBudget v U (i j) y) atTop (𝓝 (M * κ v y U)) := by
  have h := lower law hi ht U
  rw [(squeeze law null).1] at h
  refine tendsto_of_le_liminf_of_limsup_le h ?_
  exact (limsup_le_limsup_of_le (u := fun n => localBudget v U n y) hi).trans_eq
    (continuity_set law null)

/-- Along the same sequence the unweighted count ratio tends to the
conditional probability. Positivity is only needed for this division. -/
theorem ratio (law : Law v y M) (pos : 0 < M) {i : ℕ → ℕ} (hi : Tendsto i atTop atTop)
    (ht : Tendsto (fun j => budget v (i j) y) atTop (𝓝 M))
    {U : Set ℂ} (null : κ v y (edge (slice v y) U) = 0) :
    Tendsto (fun j => (count v y U (i j) : ℝ≥0∞) / count v y univ (i j)) atTop
      (𝓝 (κ v y U)) := by
  have h := ENNReal.Tendsto.div (simultaneous law hi ht null) (Or.inr pos.ne') ht
    (Or.inl law.finite)
  have eq (n : ℕ) : localBudget v U n y / budget v n y =
      (count v y U n : ℝ≥0∞) / count v y univ n := by
    have a : weight n ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity : 0 < (125/169 : ℝ)^n)).ne'
    exact ENNReal.mul_div_mul_left _ _ a ENNReal.ofReal_ne_top
  rw [mul_comm M,ENNReal.mul_div_cancel_right pos.ne' law.finite] at h
  simp only [eq] at h
  exact h

end SliceOscillations.Maximizing
