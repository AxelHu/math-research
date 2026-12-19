import MultiplicativeConvolutions.ScaledPolynomialWitness

/-! The scaled monomial coefficients in the local witness theorem are
the exact coefficients after precomposing with a signed, invertible
diagonal similarity clock state. The error estimate is needed only
almost everywhere for the product law. -/
noncomputable section
namespace MultiplicativeConvolutions.DiagonalTaylorRescaling
open Set MeasureTheory Finset
open MultiplicativeConvolutions.PolynomialPerturbation
open MultiplicativeConvolutions.ScaledPolynomialWitness
open scoped ENNReal

variable {I J : Type*} [Fintype I] [Fintype J]

def degree (e : I→₀ℕ) : ℕ := ∑ i∈e.support,e i

def multiplier (e : I→₀ℕ) (v : I→ℝ) : ℝ := ∏ i∈e.support,(v i)^(e i)

omit [Fintype I] in
theorem eval_diagonal_rescale (d : J→I→₀ℕ) (c : J→ℝ) (q : ℝ) (v y : I→ℝ) :
    MvPolynomial.eval (fun i=>q*v i*y i) (poly d c) =
      MvPolynomial.eval y (poly d (fun j=>(q^(degree (d j))*multiplier (d j) v)*c j)) := by
  simp only [poly,map_sum,MvPolynomial.eval_monomial,Finsupp.prod]
  refine Finset.sum_congr rfl fun j _=>?_
  simp only [mul_pow,Finset.prod_mul_distrib,degree,multiplier]
  rw [Finset.prod_pow_eq_pow_sum]
  ring

omit [Fintype I] [Fintype J] in
theorem multiplier_abs_lower (e : I→₀ℕ) (v : I→ℝ) {β : ℝ} (hβ0 : 0<β) (hβ1 : β≤1)
    (hv : ∀ i,β≤|v i|) {M : ℕ} (hD : degree e≤M) :
    β^M≤|multiplier e v| := by
  rw [multiplier,Finset.abs_prod]
  simp only [abs_pow]
  calc
    _ ≤ β^(degree e) := pow_le_pow_of_le_one hβ0.le hβ1 hD
    _ = ∏ i∈e.support,β^(e i) := (Finset.prod_pow_eq_pow_sum _ _ _).symm
    _ ≤ _ := Finset.prod_le_prod (fun i _=>by positivity)
      (fun i _=>pow_le_pow_left₀ hβ0.le (hv i) _)

theorem witness_from_diagonal_taylor_error (μ : I→Measure ℝ) [∀ i,IsFiniteMeasure (μ i)]
    (hμ : ∀ i,(μ i).support.Infinite) (d : J→I→₀ℕ) (hd : Function.Injective d)
    (M : ℕ) (hD : ∀ j,degree (d j)≤M)
    {a β L : ℝ} (ha : 0<a) (hβ : 0<β) (hβ1 : β≤1) (hL : 0≤L) :
    ∃ ε k : ℝ,0<ε ∧ 0<k ∧ ∃ p : ℝ≥0∞,0<p ∧
      ∀ (q : ℝ),0<q → q<ε → ∀ (c : J→ℝ) (v : I→ℝ),a≤‖c‖ → (∀ i,β≤|v i|) →
        ∀ f : (I→ℝ)→ℝ,
        (∀ᵐ y ∂Measure.pi μ,
          |f y-MvPolynomial.eval (fun i=>q*v i*y i) (poly d c)|≤L*q^(M+1)) →
        p≤(Measure.pi μ) {y | k*q^M < |f y|} := by
  obtain ⟨ε,k,hε,hk,p,hp,H⟩ := scaled_remainder_keeps_positive_mass μ hμ d hd
    (degree ∘ d) M hD ha (pow_pos hβ M) hL
  refine ⟨ε,k,hε,hk,p,hp,fun q hq hqε c v hc hv f hf=>?_⟩
  refine H q hq hqε c (fun j=>multiplier (d j) v) hc
    (fun j=>multiplier_abs_lower (d j) v hβ hβ1 hv (hD j)) f ?_
  exact hf.mono fun y hy=>by
    rw [eval_diagonal_rescale d c q v y] at hy
    exact hy


end MultiplicativeConvolutions.DiagonalTaylorRescaling
