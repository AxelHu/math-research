import SharpCritical.Returns

/-! Repeated trials after finite observed histories. Each trial may depend on the
observed prefix. It suffices to have a uniform conditional chance of success
on each finite atom, with a different lower bound for each requested accuracy. -/

noncomputable section

namespace SharpCritical

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped Topology ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] {P : Measure X} [IsFiniteMeasure P]
  {s : ℕ → Set X}

/-- The atoms at time n resolve all earlier successes. The next failure
occupies at most a fixed fraction of each atom. -/
def Trials (P : Measure X) (s : ℕ → Set X) : Prop :=
  ∃ p : ℝ, 0 ≤ p ∧ p < 1 ∧ ∀ n, ∃ cells : Finset (Set X),
    (↑cells : Set (Set X)).PairwiseDisjoint id ∧
    (∀ x, ∃ B ∈ cells, x ∈ B) ∧
    ∀ B ∈ cells, MeasurableSet B ∧ P.real (B \ s n) ≤ p * P.real B ∧
      ∀ j < n, ∀ x ∈ B, ∀ y ∈ B, x ∈ s j → y ∈ s j

/-- The failure estimate is iterated without assuming independence. -/
theorem ae_frequent_of_trials (hs : Trials P s) :
    ∀ᵐ x ∂P, ∃ᶠ n in atTop, x ∈ s n := by
  classical
  obtain ⟨p, hp, hlt, hstep⟩ := hs
  rw [show (fun x => ∃ᶠ n in atTop, x ∈ s n) =
      fun x => ∀ a : ℕ, ∃ n ≥ a, x ∈ s n from
      funext (fun _ => propext frequently_atTop), ae_all_iff]
  intro a
  let M (n : ℕ) := {x | ∀ j, a ≤ j → j < a + n → x ∉ s j}
  have hbound : ∀ n, P.real (M n) ≤ p ^ n * P.real univ := by
    intro n
    induction n with
    | zero =>
      rw [pow_zero, one_mul]
      exact measureReal_mono (subset_univ _)
    | succ n ih =>
      obtain ⟨cells, hdis, hcov, hcell⟩ := hstep (a + n)
      let I := cells.filter (fun B => B ⊆ M n)
      have hi : I ⊆ cells := Finset.filter_subset _ _
      have hall : M (n + 1) ⊆ ⋃ B ∈ I, B \ s (a + n) := by
        intro x hx
        obtain ⟨B, hB, hxB⟩ := hcov x
        have hsB : B ⊆ M n := by
          intro y hy j haj hj hyj
          exact hx j haj (by omega)
            ((hcell B hB).2.2 j hj y hy x hxB hyj)
        exact mem_iUnion₂.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, hsB⟩,
          hxB, hx (a+n) (by omega) (by omega)⟩
      have hsub : (⋃ B ∈ I, id B) ⊆ M n := by
        intro x hx
        obtain ⟨B, hB, hxB⟩ := mem_iUnion₂.mp hx
        exact (Finset.mem_filter.mp hB).2 hxB
      have hdis' : (↑I : Set (Set X)).PairwiseDisjoint id :=
        fun B hB C hC hne => hdis (hi hB) (hi hC) hne
      have hsum : ∑ B ∈ I, P.real B ≤ P.real (M n) := by
        have heq := measureReal_biUnion_finset (μ := P) hdis'
          (fun B hB => (hcell B (hi hB)).1)
        exact heq.ge.trans (measureReal_mono hsub)
      calc
        _ ≤ P.real (⋃ B ∈ I, B \ s (a + n)) := measureReal_mono hall (measure_ne_top P _)
        _ ≤ ∑ B ∈ I, P.real (B \ s (a + n)) := measureReal_biUnion_finset_le _ _
        _ ≤ ∑ B ∈ I, p * P.real B :=
          Finset.sum_le_sum (fun B hB => (hcell B (hi hB)).2.1)
        _ = p * ∑ B ∈ I, P.real B := (Finset.mul_sum _ _ _).symm
        _ ≤ p * (p ^ n * P.real univ) := mul_le_mul_of_nonneg_left (hsum.trans ih) hp
        _ = p ^ (n+1) * P.real univ := by rw [pow_succ]; ring
  rw [ae_iff]
  let Z := {x | ¬ ∃ n ≥ a, x ∈ s n}
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hp hlt).mul_const (P.real univ)
  rw [zero_mul] at hlim
  have hz : P.real Z ≤ 0 := by
    apply ge_of_tendsto hlim
    filter_upwards with n
    have hincl : Z ⊆ M n := fun _ hx j ha _ h => hx ⟨j, ha, h⟩
    exact (measureReal_mono hincl).trans (hbound n)
  exact (measureReal_eq_zero_iff (measure_ne_top P Z)).mp
    (le_antisymm hz measureReal_nonneg)

variable {U ι : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup U] [NormedSpace ℝ U] {E K : Set X} {D : ℝ}
  {J : ι → X → U} {A : X → X →L[ℝ] U}

/-- The trial classes are countable, while projection directions and the choice
of derivative may depend on the point found after intersecting the events. -/
structure ReturnTrials (P : Measure X) (E K : Set X)
    (J : ι → X → U) (A : X → X →L[ℝ] U) (D : ℝ) where
  success : ℕ → ℕ → Set X
  trials : ∀ j, Trials P (success j)
  alignment : ∀ x ∈ K, ∃ c L : ℝ, 0 < c ∧ 0 ≤ L ∧
    ∀ i (δ : ℝ), 0 < δ → ∃ j, ∀ η : ℝ, 0 < η →
      ∀ᶠ n in atTop, x ∈ success j n →
        ∃ h ∈ Ioo 0 η, CopyAt P E (J i) (A x) D x c L δ h

theorem ReturnTrials.ae_returns (t : ReturnTrials P E K J A D) :
    ∀ᵐ x ∂P, x ∈ K → Returns P E J A D x := by
  have hf : ∀ᵐ x ∂P, ∀ j, ∃ᶠ n in atTop, x ∈ t.success j n :=
    ae_all_iff.mpr (fun j => ae_frequent_of_trials (t.trials j))
  filter_upwards [hf] with x hx
  intro hxk
  obtain ⟨c, L, hc, hL, h⟩ := t.alignment x hxk
  refine ⟨c, L, hc, hL, ?_⟩
  intro i δ hδ
  obtain ⟨j, hj⟩ := h i δ hδ
  intro he
  obtain ⟨η, hη, hno⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp he)
  obtain ⟨n, hn, hcopy⟩ := ((hx j).and_eventually (hj η hη)).exists
  obtain ⟨u, ⟨hu, hu'⟩, hc'⟩ := hcopy hn
  have hd : dist u 0 < η := by rwa [Real.dist_eq, sub_zero, abs_of_pos hu]
  exact hno hd hu hc'

end SharpCritical
