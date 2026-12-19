import MovingExceptions.CylinderSublevel

/-! The exceptional weight from the original inverse scale and the
sublevel exponent. All cylinder weights are masses on the address
space, including when two coded pieces coincide. -/
noncomputable section
namespace MovingExceptions.Strips
open Module Function MeasureTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] {μ : Measure E} [IsFiniteMeasure μ]
  {Ω ι : Type*} [MeasurableSpace Ω] {ξ : Measure Ω} [IsFiniteMeasure ξ] [Fintype ι]
  {D : Set Ω} {C : ι → Set Ω} {S : ι → Set E} {d m : ℕ}
  {M A B R p τ η β α : ℝ}

theorem bad_weight (hd : 0 < d) (hμ : μ.real Set.univ ≤ 1)
    (hξ : ξ.real Set.univ ≤ 1) (hc : ∀ i, MeasurableSet (C i))
    (hpair : Pairwise (Disjoint on C)) (hD : ∀ i, C i ⊆ D)
    (hS : ∀ i, MeasurableSet (S i)) (hM : 0 < M)
    (thick : ∀ i, M^(-α) ≤ μ.real (S i))
    (hflat : Flat μ d (M^2)⁻¹ (M^(-η)))
    (hA : 0 ≤ A) (hp : 0 < p) (hm : 1 ≤ m) (hbins : d*(B+R) < m*p)
    (hβ : 0 ≤ β) (hβ' : β ≤ 1) (htau : β < 2*τ)
    (g : Submodule ℝ E → Ω → ℝ)
    (hsub : ∀ n < d, ∀ J : Submodule ℝ E, finrank ℝ J = finrank ℝ E - n →
      Sublevel ξ D (g J) A τ)
    (pass : ∀ n < d, ∀ J : Submodule ℝ E, finrank ℝ J = finrank ℝ E - n →
      ∀ i, ∀ x ∈ C i, ∀ j : ℕ, ((2:ℝ)^j)⁻¹ ^ 2 < g J x →
        Pivot (S i) B (p/2^j) (R*(M^2)⁻¹) J) :
    ∑ i, ξ.real (C i) ≤ M^(α - η*β/d) * loss m β A (2^(-(2*τ))) := by
  have hr : 2^β * 2^(-(2*τ)) < (1:ℝ) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hmp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hpos : 0 < M^(-η) * (m:ℝ) := by positivity
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (1/(M^(-η)*m)) (by norm_num : (1:ℝ)<2)
  have hstop : 1 ≤ M^(-η)*((m:ℝ)*2^K) := by
    rw [← mul_assoc,mul_comm]
    exact ((div_lt_iff₀ hpos).mp hK).le
  have hb : d*(B*(M^2)⁻¹+R*(M^2)⁻¹) < m*(p*(M^2)⁻¹) := by
    rw [← add_mul,← mul_assoc,← mul_assoc]
    exact mul_lt_mul_of_pos_right hbins (by positivity)
  have hdy := dyadic hd hμ (fun i => ξ.real (C i)) (fun _ => measureReal_nonneg)
    (disjoint_mass hξ hc hpair) hS (by positivity) thick (by positivity) hp (by positivity)
    hβ hβ' hA (by positivity) hr hm hb hstop hflat
    (fun n hn J hJ j _ => cylinder_failure hc hpair hD (hsub n hn J hJ) j _
      (fun i x hx => pass n hn J hJ i x hx j))
  let L := loss m β A (2^(-(2*τ)))
  have hL : 0 ≤ L := zero_le_one.trans (loss_ge_one hm hβ hA hr)
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  have h : M^(-α) * ∑ i, ξ.real (C i) ≤ M^(-(η*β/d)) * L := by
    apply le_of_pow_le_pow_left₀ hd.ne' (by positivity)
    rw [mul_pow (M^(-(η*β/d))) L,← Real.rpow_mul_natCast hM.le]
    rw [neg_mul,div_mul_cancel₀ _ hd'.ne',← neg_mul,Real.rpow_mul hM.le]
    exact hdy.2
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hM (-α))
  rw [← mul_assoc,← Real.rpow_add hM,show -α+(α-η*β/d) = -(η*β/d) by ring]
  exact h

end MovingExceptions.Strips
