import MovingExceptions.MotionRows

/-! For actual minor sublevels, choose the separation constant and bin
count before specifying the parameter cell, the frequencies, the
cylinders or their common inverse scale. -/
noncomputable section
namespace MovingExceptions.Strips

open Module MeasureTheory Function Finset
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {k : ℕ} {I Z : Type*} [Fintype I] [Fintype Z]

variable [FiniteDimensional ℝ E] [MeasurableSpace E]

/-- Every continuation may supply a different row. Minor sublevels are
measured on addresses and the observation events on parameters. -/
theorem moving_weight (I Z : Type*) [Fintype I] [Fintype Z] (k d : ℕ) (hd : 0 < d)
    (A B H h R τ β : ℝ) (hA : 0 ≤ A) (hl : 0 < h)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1) (htau : β < 2*τ) :
    ∃ L : ℝ, 1 ≤ L ∧
    ∀ {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] (ξ : Measure Ω) [IsFiniteMeasure ξ]
      (μ : Measure E) [IsFiniteMeasure μ] (D : Set Ω) (C : ι → Set Ω) (S : ι → Set E)
      (M α η : ℝ) (F : Ω → Z → Fin k → E →L[ℝ] ℝ)
      (u : Submodule ℝ E → I → E) (θ : ι → Fin k → ℝ),
    μ.real Set.univ ≤ 1 → ξ.real Set.univ ≤ 1 →
    (∀ i, MeasurableSet (C i)) → Pairwise (Disjoint on C) → (∀ i, C i ⊆ D) →
    (∀ i, MeasurableSet (S i)) → 0 < M → (∀ i, M^(-α) ≤ μ.real (S i)) →
    Flat μ d (M^2)⁻¹ (M^(-η)) →
    (∀ x ∈ D, ∀ z a, ‖F x z a‖ ≤ B) → (∀ i a, |θ i a| ≤ H) →
    (∀ i, ∃ a, h ≤ |θ i a|) → (∀ J i, u J i ∈ J ∧ ‖u J i‖ ≤ 1) →
    (∀ n < d, ∀ J : Submodule ℝ E, finrank ℝ J = finrank ℝ E - n →
      Sublevel ξ D (fun x => minors (columns (F x) (u J))) A τ) →
    (∀ i, ∀ x ∈ C i, ∀ z, ∃ c, ∀ a ∈ S i, |row (F x z) (θ i) a - c| ≤ R*(M^2)⁻¹) →
    ∑ i, ξ.real (C i) ≤ M^(α-η*β/d)*L := by
  obtain ⟨p,hp,hvis⟩ := minor_witness k (I × Z) B h hl
  obtain ⟨m,hm⟩ := exists_nat_gt (max 0 (d*(k*(H*B)+R)/p))
  have hm' : 0 < (m:ℝ) := (le_max_left _ _).trans_lt hm
  have hm1 : 1 ≤ m := by exact_mod_cast (show (0:ℝ) < m from hm')
  have hb := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt hm)
  have hr : 2^β * 2^(-(2*τ)) < (1:ℝ) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  refine ⟨_,loss_ge_one hm1 hβ hA hr,?_⟩
  intro Ω ι _ _ ξ _ μ _ D C S M α η F u θ hμ hξ hc hpair hD hS hM hs hf
    hF hθ hh hu hsub hrow
  refine bad_weight hd hμ hξ hc hpair hD hS hM hs hf hA hp hm1 hb hβ hβ' htau
    (fun J x => minors (columns (F x) (u J))) hsub ?_
  intro n hn J hJ i x hx j hj
  exact pivot_of_minors (D:=F x) (u:=u J) (θ:=θ i) hvis (hF x (hD i hx)) (hθ i) (hh i)
    (hu J) (hrow i x hx) j hj

end MovingExceptions.Strips
