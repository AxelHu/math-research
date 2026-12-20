import DependentRotations.WeakRotations

/-!
# Direct transfer of a rare-test bound under the original word law

A uniform upper bound on all coset averages costs only one factor of
the lower comparison constant.
-/

noncomputable section
namespace DependentRotations.Mixing
open Filter MeasureTheory Finset

theorem rare_transfer {U : Type*} [Fintype U] {p q f a : U → ℝ} {C δ β : ℝ}
    (hC : 0 < C) (hq : Weights q) (hl : ∀ i, C⁻¹*p i ≤ q i)
    (hf : ∀ i, 0 ≤ f i) (ha : ∀ i, a i ≤ β)
    (h : |∑ i, q i * (f i - a i)| ≤ δ) :
    ∑ i, p i * f i ≤ C * (β + δ) := by
  have hu : ∑ i, q i * a i ≤ β := by
    calc
      _ ≤ ∑ i, q i * β := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha i) (hq.nonneg i)
      _ = β := by rw [← sum_mul, hq.total, one_mul]
  have hv := (abs_le.mp h).2
  simp only [mul_sub, sum_sub_distrib] at hv
  apply (inv_mul_le_iff₀ hC).mp
  calc
    _ = ∑ i, (C⁻¹*p i) * f i := by rw [mul_sum]; simp only [mul_assoc]
    _ ≤ ∑ i, q i * f i := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hl i) (hf i)
    _ ≤ β + δ := by linarith

variable {K α E : Type*} [DecidableEq α] [Group K] [TopologicalSpace K]
  [IsTopologicalGroup K] [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (ρ : K →* (E ≃ₗᵢ[ℝ] E))
  (H : Subgroup K) [H.Normal] [CompactSpace H] [MeasurableMul H]
  (μ : Measure H) [IsProbabilityMeasure μ] [μ.IsHaarMeasure]

variable [Fintype α] [FiniteDimensional ℝ E]
  {v : α → K} {p : List α → ℝ} {C A P γ D : ℝ} {b : ℕ}

theorem rare_rotations (hc : ∀ y, Continuous fun g : H => ρ g.val y)
    (J : Subgroup (K ⧸ H)) [J.FiniteIndex] [IsMulCommutative J]
    (h : WordSource p C) (hf : ∀ w, 0 < p w) (hb : 0 < b)
    (hγ : 0 < γ) (hD : 0 ≤ D)
    (hdrop : ∀ N : ℕ, 0 < N → ∀ y,
      sourceCost (rotationWords ρ H μ v) p b N y ≤ D * (N:ℝ)^(-γ) * ‖y‖^2)
    (hn : EqualCountNets H.subtype (fun g h : H => rotationDist ρ g h) v b)
    (hA : 0 ≤ A) (hP : 0 ≤ P) :
    ∃ C' : ℝ, 1 ≤ C' ∧ ∀ᶠ m : ℕ in atTop, ∀ (β : ℝ) (F : (α → ℤ) → K → ℝ),
      (∀ z x, 0 ≤ F z x) → (∀ z x, F z x ≤ 1) →
      (∀ z (x : K) (g h : H), ‖F z (x*g.val) - F z (x*h.val)‖ ≤ rotationDist ρ g h * (m:ℝ)^P) →
      (∀ z x, ∫ g : H, F z (x*g.val) ∂μ ≤ β) →
      ∑ w, marginal p m w * F (counts (List.ofFn w)) (wordValue v (List.ofFn w))⁻¹
        ≤ C' * (β + (m:ℝ)^(-A)) := by
  obtain ⟨k,_,hw⟩ := compare_rotations ρ H μ hc J h hf hb hγ hD hdrop hn hA hP
  have hC := one_le_pow₀ h.one_le (n := 2*k)
  refine ⟨_, hC, ?_⟩
  filter_upwards [hw] with m hmix
  intro β F hlo hup hLip hav
  have hbound (z : α → ℤ) (x : K) : ‖F z x‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hlo z x)]
    exact hup z x
  exact rare_transfer (zero_lt_one.trans_le hC) hmix.1 (fun i => (hmix.2.1 i).1)
    (fun _ => hlo _ _) (fun _ => hav _ _) (hmix.2.2 F hbound hLip)

end DependentRotations.Mixing
