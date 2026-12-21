import CutOverlaps.Drift

/-! A single large measurable set and one additive constant
work for all partial sums at any fixed strict sub-mean slope. -/

noncomputable section
open Set MeasureTheory Filter Topology
namespace CutOverlaps.Drift

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {T : X → X} {f : X → ℝ} {a ε C : ℝ}

theorem uniform_upper (h : Ergodic T μ) (mf : Measurable f) (it : Integrable f μ)
    (nn : ∀ x, 0 ≤ f x) (above : (∫ x, f x ∂μ) < a) (pos : 0 < ε) :
    ∃ B : Set X, MeasurableSet B ∧ μ.real Bᶜ ≤ ε ∧
      ∃ k : ℕ, ∀ x ∈ B, ∀ n, total T f n x ≤ k+n*a := by
  have dec : Antitone (excess T f a) := by
    intro i j le x h
    obtain ⟨n,hit⟩ := h
    exact ⟨n,(add_le_add (Nat.cast_le.mpr le) le_rfl).trans_lt hit⟩
  have sets := measurable h.measurable mf a
  have seq := tendsto_measure_iInter_atTop (μ := μ)
    (fun i => (sets i).nullMeasurableSet) dec ⟨0,measure_ne_top _ _⟩
  rw [null h mf it nn above] at seq
  obtain ⟨k,hk⟩ := (seq.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr pos))).exists
  have p : μ.real (excess T f a k) ≤ ε := by
    have q := ENNReal.toReal_mono ENNReal.ofReal_ne_top (le_of_lt hk)
    rwa [ENNReal.toReal_ofReal pos.le] at q
  refine ⟨(excess T f a k)ᶜ,(sets k).compl,by rwa [compl_compl],k,?_⟩
  exact fun _ hx n => le_of_not_gt (fun hn => hx ⟨n,hn⟩)

theorem uniform_lower (h : Ergodic T μ) (mf : Measurable f) (it : Integrable f μ)
    (high : ∀ x, f x ≤ C) (below : a < ∫ x, f x ∂μ) (pos : 0 < ε) :
    ∃ B : Set X, MeasurableSet B ∧ μ.real Bᶜ ≤ ε ∧
      ∃ k : ℕ, ∀ x ∈ B, ∀ n, n*a ≤ total T f n x + k := by
  have cmp : (∫ x, C - f x ∂μ) < C-a := by
    rw [integral_sub (integrable_const _) it,integral_const,probReal_univ,one_smul]
    exact sub_lt_sub_left below _
  obtain ⟨B,mB,price,k,all⟩ := uniform_upper h (measurable_const.sub mf)
    ((integrable_const C).sub it) (fun x => sub_nonneg.mpr (high x)) cmp pos
  refine ⟨B,mB,price,k,?_⟩
  intro x hx n
  have q := all x hx n
  simp only [total,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at q
  unfold total
  linarith only [q]

end CutOverlaps.Drift
