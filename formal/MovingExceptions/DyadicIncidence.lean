import MovingExceptions.PivotBudget

/-! Incidence against a flat subprobability with a finite sequence
of sublevel bounds. The constant does not depend on K. -/
noncomputable section
namespace MovingExceptions.Strips
open Module MeasureTheory Finset
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
  {ι : Type*} [Fintype ι] {S : ι → Set E} {d m K : ℕ}
  {a B r t p δ β A ρ : ℝ}

/-- Use all good scales up to the point at which ignoring the incidence
entirely costs no more than the estimate from the strip count. -/
theorem dyadic (hd : 0 < d) (hμ : μ.real Set.univ ≤ 1)
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i, w i ≤ 1)
    (hS : ∀ i, MeasurableSet (S i)) (ha : 0 ≤ a) (thick : ∀ i, a ≤ μ.real (S i))
    (ht : 0 < t) (hp : 0 < p) (hδ : 0 ≤ δ) (hβ : 0 ≤ β) (hβ' : β ≤ 1)
    (hA : 0 ≤ A) (hρ : 0 ≤ ρ) (hr : 2^β*ρ < 1)
    (hm : 1 ≤ m) (hbins : d*(B*t+r) < (m:ℝ)*(p*t)) (hK : 1 ≤ δ*((m:ℝ)*2^K))
    (hflat : Flat μ d t δ)
    (hbad : ∀ n < d, ∀ J : Submodule ℝ E, finrank ℝ J = finrank ℝ E - n →
      ∀ j < K, ∑ i, w i * miss (Pivot (S i) B (p/2^j) r J) ≤ A*ρ^j) :
    (∫ x, (∑ i, (S i).indicator (fun _ => w i) x)^d ∂μ) ≤ δ^β * (loss m β A ρ)^d ∧
    (a * ∑ i, w i)^d ≤ δ^β * (loss m β A ρ)^d := by
  let s := t / d
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have hs : 0 < s := div_pos ht hd'
  have heq : (d:ℝ)*s = t := mul_div_cancel₀ _ hd'.ne'
  have hbins' : B*t+r < (m:ℝ)*(p*s) := by
    apply lt_of_mul_lt_mul_left _ hd'.le
    calc
      _ < (m:ℝ)*(p*t) := hbins
      _ = _ := by rw [← heq]; ring
  have hstep : ∀ n < d, ∀ J : Submodule ℝ E, finrank ℝ J = finrank ℝ E - n →
      ∃ y : ι → ℝ, (∀ i, StepBound (S i) J B r (d*s) s δ β (y i)) ∧
        ∑ i, w i * y i ≤ loss m β A ρ := by
    rw [heq]
    intro n hn J hJ
    refine ⟨fun i => cost m K β (level (S i) J B r p),
      fun i => dyadic_step (S i) J hm hp hβ hδ hbins' hK,?_⟩
    exact cost_le w hsum (fun i => level (S i) J B r p) hA hρ hr (hbad n hn J hJ) m
  have hflat' : Flat μ d (d*s) δ := heq.symm ▸ hflat
  have hL := loss_ge_one hm hβ hA hr
  exact ⟨fractional_integral hμ w hw hsum hS hs hδ hβ hβ' hL hflat' hstep,
    fractional hd hμ w hw hsum hS ha thick hs hδ hβ hβ' hL hflat' hstep⟩

end MovingExceptions.Strips
