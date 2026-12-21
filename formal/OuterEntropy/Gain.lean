import OuterEntropy.Potential

/-! The payoff is maximized against all further deletions. -/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace OuterEntropy.Pruning

variable {Ω ι : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : ι → MeasurableSpace Ω} {t : ι → ℝ} {A : Set Ω}

lemma cost_le (ht : ∀ i, 0 ≤ t i) (hs : Summable t) (B : Cuts D) :
    (∑' i, t i * μ.real (B.val i)) ≤ ∑' i, t i :=
  (cost_summable μ ht hs B).tsum_le_tsum
    (fun i => mul_le_of_le_one_right (ht i) measureReal_le_one) hs

lemma exists_maximal [Countable ι] (hA : MeasurableSet A)
    (sub : ∀ i, D i ≤ m) (ht : ∀ i, 0 ≤ t i) (hs : Summable t) :
    ∃ B : Cuts D, μ.real A - ∑' i, t i ≤ μ.real (keep A B) ∧
      ∀ C, B ≤ C → potential μ t A C ≤ potential μ t A B := by
  let b : Cuts D := ⟨fun _ => ∅, fun i => @MeasurableSet.empty Ω (D i)⟩
  let R : ℝ := 1 + ∑' i, t i
  let F := fun B : Cuts D => R - potential μ t A B
  have hn (B : Cuts D) : 0 ≤ F B :=
    sub_nonneg.mpr (add_le_add measureReal_le_one (cost_le ht hs B))
  have h : ∀ x : ℕ → Cuts D, Monotone x →
      ∃ y, (∀ n, x n ≤ y) ∧ Tendsto (fun n => F (x n)) atTop (𝓝 (F y)) := by
    intro x hx
    obtain ⟨y,hy,hl⟩ := increasing_cost_limit (μ := μ) hA sub ht hs x hx
    exact ⟨y,hy,hl.const_sub R⟩
  obtain ⟨B, hB, hmax⟩ := upper_minimum b F hn h
  have hv : potential μ t A b = μ.real A := by simp [b, potential, keep]
  have hw : μ.real A ≤ potential μ t A B := hv ▸ (sub_le_sub_iff_left R).mp hB
  refine ⟨B, ?_, fun C hC => (sub_le_sub_iff_left R).mp (hmax C hC)⟩
  exact sub_le_iff_le_add.mpr (hw.trans (add_le_add le_rfl (cost_le ht hs B)))

end OuterEntropy.Pruning
