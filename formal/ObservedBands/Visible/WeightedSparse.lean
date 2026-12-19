import ObservedBands.Visible.Scale

/-! Uniform sparse spectrum for the unit ball of Lipschitz amplitudes.
The exceptional cover works simultaneously at every amplitude. -/

noncomputable section
namespace Visible
open Real MeasureTheory Finset Filter Topology Metric Set PeakFlat.ActualFourierLaw

variable {d N : ℕ} {M ε α β τ Q : ℝ}

theorem total_error (h : Budget d ε α β) (ht : 0<τ) (hm : 1≤M)
    (hl : (M^β)^4 ≤ (N:ℝ)) (hu : (N:ℝ)≤(M^β)^6)
    (ha : √(d:ℝ)/τ+1≤M^β) :
    meshError d N τ + (N:ℝ)^d*(M^2)^(-α) ≤ M^(-β) := by
  have hp := zero_lt_one.trans_le hm
  have hx : 0<M^β := by positivity
  have hn : 0<(N:ℝ) := (show 0<(M^β)^4 by positivity).trans_le hl
  have he : meshError d N τ ≤ √(d:ℝ)/((M^β)^2*τ) := by
    rw [meshError,sqrt_div (Nat.cast_nonneg _),sqrt_mul hn.le,sqrt_sq ht.le]
    have hl' : (M^β)^2≤√(N:ℝ) := by
      have hi := Real.sqrt_le_sqrt hl
      rwa [show (M^β)^4=((M^β)^2)^2 by ring,sqrt_sq (sq_nonneg _)] at hi
    exact div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_right hl' ht.le)
  refine (add_le_add he (tail_error h hm hu)).trans ?_
  rw [Real.rpow_neg hp.le]
  field_simp at ha ⊢
  linarith only [ha]

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

def WeightedSparse (ν : Measure V) (K : Set V) : Prop :=
  ∀ ε : ℝ, 0<ε → ∃ β : ℝ, 0<β ∧ ∀ C : ℝ, ∀ᶠ M : ℝ in atTop,
    ∃ G : Finset V, (G.card:ℝ)≤M^ε ∧
      ∀ ξ : V, ‖ξ‖≤C*M → ¬Covered G ξ →
      ∀ (f : V → ℂ) (A : ℝ), Amplitude K f A →
        ‖transform ν f ξ‖ ≤ A*M^(-β)

theorem sparse_transfer {ν : Measure V} [IsProbabilityMeasure ν] (h : Sparse ν)
    {K : Set V} (hc : IsCompact K) (ha : ∀ᵐ x ∂ν, x∈K)
    (hq : 0<Q) (hb : ∀ x∈K, ‖x‖≤Q) : WeightedSparse ν K := by
  intro ε hε
  obtain ⟨α,hα,hf⟩ := h (ε/4) (by positivity)
  let b := stdOrthonormalBasis ℝ V
  let d := Fintype.card (Fin (Module.finrank ℝ V))
  obtain ⟨β,hβ⟩ := choose_budget d hε hα
  let τ := 1/(4*Q)
  have ht : 0<τ := by unfold τ; positivity
  have hQ : 4*τ*Q≤1 := by unfold τ; field_simp; exact le_rfl
  refine ⟨β,hβ.positive,fun C => ?_⟩
  have hv := tendsto_rpow_atTop hβ.positive
  filter_upwards [eventually_ge_atTop (1:ℝ),eventually_ge_atTop (C+2*d*τ),
    hv.eventually (eventually_ge_atTop 2),
    hv.eventually (eventually_ge_atTop (√(d:ℝ)/τ+1)),
    (tendsto_pow_atTop (by decide : (2:ℕ)≠0)).eventually hf] with M hm hR hx hy hF
  obtain ⟨F,hF,hz⟩ := hF
  obtain ⟨hn,hl,hu⟩ := resolution_bounds hx
  let N := resolution M β
  have hN : (N:ℝ)≤M := resolution_le hβ hm hu
  have hr : C*M+2*((d:ℝ)*((N:ℝ)*τ))≤M^2 := by
    linarith only [mul_le_mul_of_nonneg_right hR (zero_le_one.trans hm),
      mul_le_mul_of_nonneg_right hN (by positivity : 0≤(d:ℝ)*τ)]
  obtain ⟨G,hG,hL⟩ := simultaneous ν b hn ht hQ hc ha hb F hz hr
  refine ⟨G,?_,fun ξ hξ hg f A hA =>
    (hL ξ hξ hg f A hA).trans (mul_le_mul_of_nonneg_left
      (total_error hβ ht hm hl hu hy) hA.nonnegative)⟩
  have hh : (G.card:ℝ)≤(F.card:ℝ)*(N:ℝ)^d*(N:ℝ)^d := by exact_mod_cast hG
  exact hh.trans (enlarged_count hβ hm hu hF)

end Visible
