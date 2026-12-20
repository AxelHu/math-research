import SparseReturns.Probability

/-!
# Adaptive witness theorem with explicit constants

The number of letters and the grid point can depend on the sample.
A witness supplies its residue representatives, together with the
numerical tolerance for the projection.
-/

open Real MeasureTheory TwoStrips FibreEntropy

namespace SparseReturns
noncomputable section

/-- A projected grid with a separated list of residues and an error margin. -/
def Passes (M L : ℕ) (T R x : ℝ) : Prop :=
  ∃ (y : ℝ) (h i j m b : ℕ) (v : Fin b → Square M),
    h*i < M ∧ h*j < M ∧ 0 < m ∧ m.Coprime 6 ∧
    IntegralReal (m*((stride i j-1)^h*y)) ∧
    m * ((2:ℝ)^h * (2*(6^(2*M)*|x-y|)+1/L)) < 1 ∧
    Function.Injective (fun r => value ((stride i j-1)^h*y) (v r)) ∧
    4*exp (T/24) ≤ b ∧ ((h:ℝ)+1)*T ≤ 16*R

theorem passes_rich {M L : ℕ} {T R x : ℝ}
    (hL : 0 < L) (hT : 0 < T) (hR : 0 < R) (h : Passes M L T R x) :
    Rich (letters (2*M) L x) ((M:ℝ)^2 * (T^2/(384*R))) := by
  obtain ⟨y,k,i,j,m,b,v,hi,hj,hm,hc,hy,ht,hv,hb,hk⟩ := h
  have hbp : 0 < (b:ℝ) := lt_of_lt_of_le (by positivity) hb
  have hbp' : 0 < b := by exact_mod_cast hbp
  letI : Nonempty (Fin b) := ⟨⟨0,hbp'⟩⟩
  refine projected_rich (R := exp (T/24)) hi hj hm hc hL hy ht hv (exp_pos _) (by simpa using hb) ?_
  · rw [Real.log_exp]
    have hstep : ((k:ℝ)+1)*(T^2/(384*R)) ≤ T/24 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [mul_le_mul_of_nonneg_right hk hT.le]
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hstep (sq_nonneg _)

/-- The probability bound for an adaptive list of high-order differences. -/
theorem sparse_return_test {M L : ℕ} {T R : ℝ}
    {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h₂ : Invariant μ 2) (h₃ : Invariant μ 3)
    (hM : 0 < M) (hL : 0 < L) (hT : 0 < T) (hR : 0 < R)
    {s : Set ℝ} (hs : MeasurableSet s) (h : ∀ x ∈ s, Passes M L T R x) :
    μ.real s * T^2 ≤ 1536*R*gridEntropy μ L := by
  have ht := square_event h₂ h₃ hs
    (fun x hx => passes_rich hL hT hR (h x hx)) hM
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at ht
  nlinarith

end
end SparseReturns
