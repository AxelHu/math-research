import CutOverlaps.PredictWord

/-!
# Restricting a comparison to a good set

No measurability of the good set with respect to the already observed
symbols is needed. A single set may depend on infinitely many future symbols.
-/

noncomputable section
open Set MeasureTheory Finset
namespace CutOverlaps.Record

variable {Ω α : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {m : ℕ → MeasurableSpace Ω}
    {X : ℕ → Ω → α} {F : ℕ → Ω → ℝ}

lemma refund {S : Ω → ℝ} (ms : Measurable S) (ns : ∀ x, 0 ≤ S x)
    {W G : Set Ω} {b : ℝ} (hg : ∀ x ∈ W ∩ G, S x ≤ b) :
    μ.real (W ∩ G) ≤ Real.exp b * ∫ x in W, Real.exp (-S x) ∂μ := by
  let L := {x | S x ≤ b}
  have ml : MeasurableSet L := measurableSet_le ms measurable_const
  have sub : W ∩ G ⊆ W ∩ L := fun x hx => ⟨hx.1,hg x hx⟩
  refine (measureReal_mono sub).trans ?_
  have it := exp_weight_integrable (μ := μ) ms ns
  have le : (∫ _ in W ∩ L, Real.exp (-b) ∂μ) ≤ ∫ x in W, Real.exp (-S x) ∂μ := by
    have ae : ∀ᵐ x ∂μ.restrict (W ∩ L), x ∈ L :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (ae_restrict_mem ml)
    refine (setIntegral_mono_ae_restrict (integrable_const _).integrableOn
      it.integrableOn ?_).trans ?_
    · filter_upwards [ae] with x hx
      exact Real.exp_le_exp.mpr (neg_le_neg hx)
    · refine setIntegral_mono_set it.integrableOn ?_ ?_
      · filter_upwards with x
        exact (Real.exp_pos _).le
      · filter_upwards with x
        exact fun hx => hx.1
  rw [setIntegral_const, smul_eq_mul, Real.exp_neg, ← div_eq_mul_inv] at le
  rw [mul_comm]
  exact (div_le_iff₀ (Real.exp_pos _)).mp le

theorem retained (h : Record m X F m₀) {D G : Set Ω}
    (hd : MeasurableSet[m 0] D) {p : ℕ → α → ℝ} (hn : ∀ i a, 0 ≤ p i a)
    {n : ℕ} (hp : ∀ i, i < n → ∀ a, ∀ᵐ x ∂μ, x ∈ D →
      μ[({z | X i z = a} : Set Ω).indicator (fun _ => (1:ℝ)) | m i] x ≤
        Real.exp (F i x) * p i a) (E : Finset (Fin n → α))
    {b : ℝ} (hg : ∀ x ∈ G, (∑ i ∈ range n, F i x) ≤ b) :
    μ.real ((D ∩ {x | (fun i : Fin n => X i x) ∈ E}) ∩ G) ≤
      (Real.exp b * μ.real D) * ∑ y ∈ E, ∏ i : Fin n, p i (y i) := by
  let U := fun y : Fin n → α => D ∩ word X y ∩ G
  have inc : (D ∩ {x | (fun i : Fin n => X i x) ∈ E}) ∩ G ⊆ ⋃ y ∈ E, U y := by
    rintro x ⟨⟨d,e⟩,g⟩
    exact mem_iUnion₂.mpr ⟨fun i => X i x,e,⟨d,fun _ => rfl⟩,g⟩
  refine (measureReal_mono inc (measure_ne_top μ _)).trans ((measureReal_biUnion_finset_le E U).trans ?_)
  rw [Finset.mul_sum]
  refine sum_le_sum ?_
  intro y _
  have nu : ∀ x, 0 ≤ ∑ i ∈ range n, F i x := fun x => sum_nonneg fun i _ => h.nn i x
  refine (refund ((h.cost n).mono (h.full n) le_rfl) nu
    (W := D ∩ word X y) (G := G) (b := b) (fun x hx => hg x hx.2)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h.discounted hd hn hp y) (Real.exp_pos _).le

end CutOverlaps.Record
