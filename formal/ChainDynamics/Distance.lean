import ChainDynamics.Best
import ChainDynamics.Lower
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Real.Sqrt

/-! Quantitative distance to a chain. For crossing probability p, a
maximum-mass finite chain leaves out mass at most sqrt(h p), where h
is the number of integer rank levels strictly between the endpoints. -/

noncomputable section

namespace AnalyticSpectrum.Uncross

open MeasureTheory Finset

private theorem remove_error {L R n : ℝ} (hn : 0 ≤ n) (hl : 0 ≤ L) (hr : 0 ≤ R)
    (h : ∀ δ : ℝ, 0 < δ → ∃ u : ℝ, u ^ 2 ≤ R ∧ L ≤ u + n * δ) : L ^ 2 ≤ R := by
  suffices L ≤ Real.sqrt R by
    exact (pow_le_pow_left₀ hl this 2).trans_eq (Real.sq_sqrt hr)
  by_contra! hbad
  let δ := (L - Real.sqrt R) / (n + 1)
  have hn' : 0 < n + 1 := by linarith
  have hδ : 0 < δ := div_pos (sub_pos.mpr hbad) hn'
  have he : δ * (n + 1) = L - Real.sqrt R := div_mul_cancel₀ _ hn'.ne'
  obtain ⟨u, hu, hL⟩ := h δ hδ
  have hroot : u ≤ Real.sqrt R := by nlinarith [Real.sq_sqrt hr, Real.sqrt_nonneg R]
  linarith

variable {X : Type*} [Lattice X] [MeasurableSpace X] (D : Dimension X)
    (μ : ProbabilityMeasure X)

namespace Dimension

theorem chain_squared [MeasurableSingletonClass X] (hm : MeasurableSet (crossings X))
    (s : Set X) (hs : MeasurableSet s) (F : Finset ℕ) (hd : ∀ x ∈ s, D.dim x ∈ F) :
    ∃ t : Finset X, (t : Set X) ⊆ s ∧ Ordered (t : Set X) ∧
      ((μ : Measure X).real (s \ (t : Set X))) ^ 2 ≤ (F.card : ℝ) * crossingMass μ s := by
  obtain ⟨t, ht, ho, hmax⟩ := D.maximum_chain μ F.card F le_rfl s hd
  refine ⟨t, ht, ho, remove_error (Nat.cast_nonneg F.card) ENNReal.toReal_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (crossingMass_nonneg μ)) ?_⟩
  intro δ hδ
  obtain ⟨u, hu, huo, a, _, ha, htail⟩ := D.approximate_chain μ hm hδ F.card F le_rfl s hs hd
  refine ⟨a, ha, le_trans ?_ htail⟩
  rw [measureReal_diff ht t.finite_toSet.measurableSet,
      measureReal_diff hu u.finite_toSet.measurableSet]
  exact sub_le_sub_left (hmax u hu huo) _

variable [OrderTop X]

theorem chain_distance (op : Operations X) (hd : Measurable D.dim) :
    ∃ t : Finset X, Ordered (t : Set X) ∧
      ((μ : Measure X).real (t : Set X)ᶜ) ^ 2 ≤
        ((D.dim ⊤ - 1 : ℕ) : ℝ) * ((μ : Measure X).prod (μ : Measure X)).real (crossings X) := by
  classical
  have hm := D.measurable_crossings op hd
  haveI := D.measurable_singletons hm hd
  obtain ⟨a, ha⟩ := D.bottom_exists
  let S : Set X := ({a, ⊤} : Set X)ᶜ
  have hS : MeasurableSet S := ((measurableSet_singleton ⊤).insert a).compl
  have hdim : ∀ x ∈ S, D.dim x ∈ Finset.Ioo 0 (D.dim ⊤) := by
    intro x hx
    have hleft : a < x := lt_of_le_of_ne (ha x)
      (fun h => hx (Set.mem_insert_iff.mpr (Or.inl h.symm)))
    have hright : x < ⊤ := lt_of_le_of_ne le_top
      (fun h => hx (Set.mem_insert_iff.mpr (Or.inr h)))
    exact mem_Ioo.mpr ⟨(Nat.zero_le _).trans_lt (D.strict hleft), D.strict hright⟩
  obtain ⟨t, _, ho, hb⟩ := D.chain_squared μ hm S hS _ hdim
  rw [Nat.card_Ioo, Nat.sub_zero] at hb
  let T := insert a (insert ⊤ t)
  have hsub : (T : Set X)ᶜ ⊆ S \ (t : Set X) := by
    intro x hx
    simp only [T, Set.mem_compl_iff, mem_coe, mem_insert, not_or] at hx
    exact ⟨fun he => (Set.mem_insert_iff.mp he).elim hx.1 hx.2.1, hx.2.2⟩
  refine ⟨T, ?_, ?_⟩
  · intro x hx y hy
    simp only [T, mem_coe, mem_insert] at hx hy
    rcases hx with rfl | rfl | hx
    · exact Or.inl (ha y)
    · exact Or.inr le_top
    rcases hy with rfl | rfl | hy
    · exact Or.inr (ha x)
    · exact Or.inl le_top
    exact ho x hx y hy
  · have hp := crossingMass_mono μ hm MeasurableSet.univ hS (Set.subset_univ _)
    rw [crossingMass_univ μ hm] at hp
    exact (pow_le_pow_left₀ ENNReal.toReal_nonneg (measureReal_mono hsub) 2).trans
      (hb.trans (mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)))

end Dimension

end AnalyticSpectrum.Uncross
