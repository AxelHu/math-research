import CutOverlaps.LocalLimit

/-!
# A positive lower bound independent of the window size

Outside one exceptional set, all sufficiently large neighborhoods
give a common positive lower bound simultaneously for all symbols.
-/

noncomputable section
open MeasureTheory Filter
open scoped Topology ENNReal
namespace CutOverlaps

variable {Ω α : Type*} [Fintype α] {m₀ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma uniform_floor {u : ℕ → α → Ω → ℝ} {p : α → Ω → ℝ}
    (hu : ∀ n a, Measurable (u n a))
    (ht : ∀ᵐ x ∂μ, ∀ a, Tendsto (fun n => u n a x) atTop (𝓝 (p a x)))
    (hp : ∀ᵐ x ∂μ, ∀ a, 0 < p a x) {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d ≤ 1 ∧ ∃ B : Set Ω, MeasurableSet B ∧ μ.real B < ε ∧
      ∀ᶠ n in atTop, ∀ x ∉ B, ∀ a, d ≤ u n a x := by
  let b (i : ℕ) : ℝ := 1/(i+1:ℝ)
  have anti : Antitone b := by
    intro i j h
    exact one_div_le_one_div_of_le (by positivity : (0:ℝ) < i+1)
      (add_le_add (Nat.cast_le.mpr h) le_rfl)
  have tend : Tendsto b atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let A (i : ℕ) := {x | ∃ j ≥ i, ∃ a, u j a x < b i}
  have mA (i : ℕ) : MeasurableSet (A i) := by
    unfold A
    simp only [Set.setOf_exists]
    refine MeasurableSet.iUnion ?_
    intro j
    by_cases h : j ≥ i
    · simp only [h,true_and,Set.setOf_exists]
      exact MeasurableSet.iUnion fun a => measurableSet_lt (hu j a) measurable_const
    · simp [h]
  have dec : Antitone A := by
    rintro i j h x ⟨k,kk,a,bad⟩
    exact ⟨k,h.trans kk,a,bad.trans_le (anti h)⟩
  have vanish : μ (⋂ i, A i) = 0 := by
    have out : ∀ᵐ x ∂μ, x ∉ ⋂ i, A i := by
      filter_upwards [ht,hp] with x t pos
      have late : ∀ᶠ i in atTop, ∀ a, b i < p a x/2 ∧
          ∀ j ≥ i, p a x/2 < u j a x := by
        refine eventually_all.mpr ?_
        intro a
        obtain ⟨j,r⟩ := eventually_atTop.mp
          ((t a).eventually_const_lt (half_lt_self (pos a)))
        filter_upwards [eventually_ge_atTop j, tend.eventually_lt_const (half_pos (pos a))]
          with i li small
        exact ⟨small,fun k ek => r k (li.trans ek)⟩
      obtain ⟨i,ok⟩ := late.exists
      intro mem
      obtain ⟨j,hj,a,bad⟩ := Set.mem_iInter.mp mem i
      exact (bad.trans (ok a).1).asymm ((ok a).2 j hj)
    rw [ae_iff] at out
    simpa only [not_not,Set.setOf_mem_eq] using out
  have t := tendsto_measure_iInter_atTop (μ := μ)
    (fun i => (mA i).nullMeasurableSet) dec ⟨0,measure_ne_top _ _⟩
  rw [vanish] at t
  have z := (ENNReal.tendsto_toReal (a := 0) (by simp)).comp t
  rw [ENNReal.toReal_zero] at z
  obtain ⟨i,small⟩ := (z.eventually_lt_const he).exists
  refine ⟨b i,one_div_pos.mpr (by positivity), (anti (Nat.zero_le i)).trans
    (by simp [b]),A i,mA i,small,?_⟩
  filter_upwards [eventually_ge_atTop i] with j hj
  intro x good a
  exact le_of_not_gt (fun bad => good ⟨j,hj,a,bad⟩)

end CutOverlaps
