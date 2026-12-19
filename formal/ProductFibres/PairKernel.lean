import ProductFibres.WideWindows
import ProductFibres.DyadicDecay

/-! Passing from anisotropic windows to the pair integral in the
short-arc argument. No covering by a target-dimensional grid is needed. -/
noncomputable section
namespace ProductFibres.Layers
open MeasureTheory Filter Metric Set
open scoped ENNReal

variable {I : Type*} [Fintype I] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  {Y : I → Type*} [∀ i, NormedAddCommGroup (Y i)] [∀ i, NormedSpace ℝ (Y i)]
  {μ : Measure E} [IsProbabilityMeasure μ]
  {u : I → ℝ} {S : ∀ i, Set (E →L[ℝ] Y i)} {ρ : ℝ}

theorem point_kernel {ξ : Measure E} [IsFiniteMeasure ξ]
    (P : ∀ i, E →L[ℝ] Y i) (y : ∀ i, Y i)
    (t : I → ℝ) (ht : ∀ i, 0 < t i)
    {D M C : ℝ} (hD : 0 ≤ D) (hM : D < M) (hC : 0 ≤ C)
    (hc : ∀ L : ℝ, 1 ≤ L → ξ.real (window P y (fun i => L*(t i)⁻¹)) ≤ C*L^D) :
    (∫⁻ x, ENNReal.ofReal ((1 + ∑ i, t i * dist (P i x) (y i))^(-M)) ∂ξ) ≤
      ENNReal.ofReal (C*dyadicCost D M) := by
  have hpositive (x : E) (i : I) : 0 ≤ t i * dist (P i x) (y i) :=
    mul_nonneg (ht i).le dist_nonneg
  apply dyadic_decay _ _ _ _ _ hD hM hC hc
  · intro x
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun i _ => hpositive x i))
  · intro L
    rw [window,setOf_forall]
    exact MeasurableSet.iInter fun i =>
      (isClosed_closedBall.preimage (P i).continuous).measurableSet
  · intro x L h i
    apply mem_closedBall.mpr
    dsimp only
    rw [← div_eq_mul_inv,le_div_iff₀' (ht i)]
    have h₁ := Finset.single_le_sum (fun j _ => hpositive x j) (Finset.mem_univ i)
    exact h₁.trans ((le_add_of_nonneg_left zero_le_one).trans h)

variable [Nonempty I]

/-- The mass lost and the constant B are uniform before the observations.
The order, widths and kernel decay may all be chosen once ξ is known.
The explicit geometric-series cost diverges only as M decreases to D
for fixed D. -/
theorem partitions.pair_kernel (hρ : 0 ≤ ρ) (h : partitions μ S u ρ) :
    ∃ H B a : ℝ, 0 < H ∧ 0 < B ∧ 0 < a ∧ ∀ᶠ R : ℝ in atTop,
      ∀ P : ∀ i, E →L[ℝ] Y i, (∀ i, P i ∈ S i) →
      ∃ ξ : Measure E, ξ ≤ μ ∧ 1 - ξ.real univ ≤ H*R^(-a) ∧
        ∀ (order : I → ℕ) (width : I → ℝ), (∀ i, 0 ≤ width i) → (∑ i, width i) = 1 →
          ∀ D M : ℝ, 0 ≤ D → (∀ i, u i ≤ (1-ρ)*D) → D < M →
          (∫⁻ z, ∫⁻ x, ENNReal.ofReal
            (R*(1+∑ i, R^(elapsed order width i) * dist (P i x) (P i z))^(-M)) ∂ξ ∂ξ) ≤
            ENNReal.ofReal (B*dyadicCost D M*R^(1-(∑ i, width i*u i))) := by
  obtain ⟨H,B,a,hH,hB,ha,hg⟩ := h.enlarged hρ
  refine ⟨H,B,a,hH,hB,ha,?_⟩
  filter_upwards [hg,eventually_gt_atTop (0:ℝ)] with R hgood hR
  intro P hP
  obtain ⟨ξ,hξ,hl,hcap⟩ := hgood P hP
  haveI : IsFiniteMeasure ξ := isFiniteMeasure_of_le μ hξ
  refine ⟨ξ,hξ,hl,?_⟩
  intro order width hw hsum D M hD hu hM
  have hu' (i : I) : u i ≤ D := (hu i).trans (mul_le_of_le_one_left hD
    (sub_le_self _ hρ))
  let p := ∑ i, width i*u i
  let T := ENNReal.ofReal (B*dyadicCost D M*R^(1-p))
  have hbound (z : E) :
      (∫⁻ x, ENNReal.ofReal
        (R*(1 + ∑ i, R^(elapsed order width i) * dist (P i x) (P i z))^(-M)) ∂ξ) ≤ T := by
    have hp := point_kernel (ξ:=ξ) P (fun i => P i z)
      (fun i => R^(elapsed order width i)) (fun _ => Real.rpow_pos_of_pos hR _)
      hD hM (show 0 ≤ B*R^(-p) by positivity) (by
        intro L hL
        simp only [← Real.rpow_neg hR.le]
        exact hcap order width hw hsum _ L D hL hu' (Or.inr ⟨hD,hu⟩))
    simp only [ENNReal.ofReal_mul hR.le]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right hp _).trans_eq ?_
    unfold T
    rw [← ENNReal.ofReal_mul hR.le,sub_eq_add_neg,Real.rpow_add hR,Real.rpow_one]
    congr 1
    ring
  refine (lintegral_mono (g:=fun _ => T) hbound).trans ?_
  rw [lintegral_const]
  exact mul_le_of_le_one_right bot_le ((hξ univ).trans_eq measure_univ)

end ProductFibres.Layers
