import DependentRotations.WeakFixed
import DependentRotations.WeakTrace
import DependentRotations.WeakExponents

/-!
# A common polynomial estimate for represented tests

The coordinate projection is a contraction to real L². Realization of
an individual family requires only an almost-everywhere identity for
each inverse word and a pointwise modulus at the identity.
-/

noncomputable section
namespace DependentRotations.Mixing
open Filter MeasureTheory

variable {G E U ι : Type*} [Group G] [MeasurableSpace G] [MeasurableMul G]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ : Measure G} [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]
  {R : G → E ≃ₗᵢ[ℝ] E} {d : G → G → ℝ}
  {T : U → E ≃ₗᵢ[ℝ] E} {J : E →L[ℝ] Lp ℝ 2 μ}
  [Fintype ι] {chart : G → ι → ℝ} {C K m A P D : ℝ}

/-- A centered lift and the required growth bounds, uniform over the words. -/
def Realized (R : G → E ≃ₗᵢ[ℝ] E) (d : G → G → ℝ)
    (T : U → E ≃ₗᵢ[ℝ] E) (J : E →L[ℝ] Lp ℝ 2 μ)
    (f : U → G → ℝ) (B : ℝ) : Prop :=
  (∀ i g, ‖f i 1 - f i g‖ ≤ d 1 g * B) ∧
  ∃ (x : E) (L : ℝ), ‖x‖ ≤ B ∧ 0 ≤ L ∧ L ≤ B ∧
    CenteredOrbit μ (orbitAction R) d x L ∧
    ∀ i, ⇑(J ((T i).symm x)) =ᵐ[μ] fun g => f i g - ∫ h, f i h ∂μ

theorem BoxChart.accuracy [Fintype U] (h : BoxChart d chart C)
    (hd : ∀ g h, d g (g*h) = d 1 h)
    (hm : MeasurableSet (closedBall d 1 (1/m^(radiusPower A P))))
    (hJ : ∀ y, ‖J y‖ ≤ ‖y‖)
    (hA : 0 ≤ A) (hP : 0 ≤ P) (hK : 0 ≤ K) (hm' : 1 ≤ m)
    (hbig : K * (1 + 3 * coverFactor C (Fintype.card ι)) ≤ m)
    (hD : netPower A P (Fintype.card ι) ≤ D)
    {q : U → ℝ} (hq : Weights q)
    (havg : ∀ L : ℝ, 0 ≤ L → ∀ x, CenteredOrbit μ (orbitAction R) d x L →
      ‖adjMean q T x‖ ≤ m^(-D) * ‖x‖ + 2 * m^(-netPower A P (Fintype.card ι)) * L)
    (f : U → G → ℝ) (hf : Realized R d T J f (K*m^P)) :
    |∑ i, q i * (f i 1 - ∫ g, f i g ∂μ)| ≤ m^(-A) := by
  obtain ⟨hl, x, L, hx, hL, hL', ho, he⟩ := hf
  let g := fun i u => f i u - ∫ h, f i h ∂μ
  have hg (i : U) (u : G) : ‖g i 1 - g i u‖ ≤ d 1 u * (K*m^P) := by
    unfold g
    rw [sub_sub_sub_cancel_right]
    exact hl i u
  have hs := Real.one_le_rpow hm' (radiusPower_pos hA hP).le
  have hm0 := zero_lt_one.trans_le hm'
  have hv := h.test_bound hd hs (by positivity : 0 ≤ K*m^P) hm hq J hJ he hg
  rw [← Real.norm_eq_abs]
  refine hv.trans ?_
  refine (add_le_add_right (mul_le_mul_of_nonneg_left (havg L hL x ho)
    (Real.sqrt_nonneg _)) _).trans ?_
  exact value_powers hK h.nonneg hm' hbig hD hx hL'

end DependentRotations.Mixing
