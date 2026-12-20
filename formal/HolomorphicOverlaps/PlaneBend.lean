import HolomorphicOverlaps.PlaneWords

/-!
# Detecting a nonzero linear term at the origin

If every reciprocal derivative is stationary at the origin, the
chain rule propagates stationarity to the word orbit. The orbit has
a nontrivial convergent subsequence already along one contraction.
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field Set Filter Topology

variable {ι : Type*} {Ω : Set ℂ} {φ : ι → ℂ → ℂ} {f : List ι} {μ : ℂ}
  {F H : ℂ → ℂ}

lemma Regular.reciprocal_comp (hF : Regular Ω F) (hH : Regular Ω H) :
    EqOn (inverseDerivative (F ∘ H)) (pullback H (inverseDerivative F)) Ω := by
  intro z hz
  rw [inverseDerivative, hF.deriv_comp hH hz, pullback, inverseDerivative, mul_inv_rev, mul_comm]

lemma Regular.reciprocal_comp_deriv (hF : Regular Ω F) (hH : Regular Ω H)
    (ho : IsOpen Ω) {z : ℂ} (hz : z ∈ Ω) :
    deriv (inverseDerivative (F ∘ H)) z =
      deriv (inverseDerivative F) (H z) +
        inverseDerivative F (H z) * deriv (inverseDerivative H) z := by
  have he := (hF.reciprocal_comp hH).eventuallyEq_of_mem (ho.mem_nhds hz)
  have hd := ((hF.reciprocal _ (hH.maps hz)).differentiableAt.hasDerivAt.comp z
    (hH.analytic _ hz).differentiableAt.hasDerivAt).mul
    (hH.reciprocal _ hz).differentiableAt.hasDerivAt
  change HasDerivAt (pullback H (inverseDerivative F)) _ z at hd
  rw [he.deriv_eq, hd.deriv, mul_assoc, inverseDerivative, inverseDerivative, mul_inv_cancel₀ (hH.noncritical _ hz),
    mul_one]
  rfl

lemma Regular.affine (hF : Regular Ω F) (ho : IsOpen Ω) (hc : IsPreconnected Ω)
    (h0 : 0 ∈ Ω) (hh : EqOn (deriv (inverseDerivative F)) 0 Ω) :
    PlaneAffine Ω F := by
  have hconst (z : ℂ) (hz : z ∈ Ω) : deriv F z = deriv F 0 := by
    apply inv_injective
    exact ho.is_const_of_deriv_eq_zero hc hF.reciprocal.differentiableOn hh hz h0
  let r := fun z => F z - deriv F 0 * z
  have hder (z : ℂ) (hz : z ∈ Ω) : HasDerivAt r 0 z := by
    have hd := (hF.analytic _ hz).differentiableAt.hasDerivAt.sub
      ((hasDerivAt_id' z).const_mul (deriv F 0))
    rw [hconst _ hz, mul_one, sub_self] at hd
    exact hd
  have he : EqOn (deriv r) 0 Ω := fun z hz => (hder z hz).deriv
  have hs : DifferentiableOn ℂ r Ω :=
    fun z hz => (hder z hz).differentiableAt.differentiableWithinAt
  refine ⟨deriv F 0, F 0, fun z hz => ?_⟩
  have hu := ho.is_const_of_deriv_eq_zero hc hs he hz h0
  simp only [r, mul_zero, sub_zero] at hu
  rw [add_comm, ← sub_eq_iff_eq_add]
  exact hu

theorem Chart.bend (h : Chart Ω φ f μ) :
    ∃ w : List ι, deriv (inverseDerivative (word φ w)) 0 ≠ 0 := by
  by_contra! hall
  obtain ⟨i, hi⟩ := h.nonlinear
  apply hi
  refine (h.letters i).affine h.domain h.connected h.zero ?_
  have hw (w : List ι) : deriv (inverseDerivative (φ i)) (word φ w 0) = 0 := by
    have hu := hall (w ++ [i])
    rw [word_append] at hu
    change deriv (inverseDerivative (φ i ∘ word φ w)) 0 = 0 at hu
    rw [(h.letters i).reciprocal_comp_deriv (h.regular w) h.domain h.zero,
      hall w, mul_zero, add_zero] at hu
    exact hu
  obtain ⟨j, hj⟩ := h.moved
  let a := fun n : ℕ => μ^n * φ j 0
  have ht : Tendsto a atTop (𝓝 (0:ℂ)) := by
    simpa [a] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one h.shrink).mul_const (φ j 0)
  have ht' : Tendsto a atTop (𝓝[≠] (0:ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht, Eventually.of_forall fun n =>
      mul_ne_zero (pow_ne_zero n h.nonzero) hj⟩
  apply (h.letters i).reciprocal.deriv.eqOn_of_preconnected_of_frequently_eq
    analyticOnNhd_const h.connected h.zero
  intro hn
  obtain ⟨n, hn'⟩ := (ht'.eventually hn).exists
  obtain ⟨w, hlin⟩ := h.iterated n
  have hval := hw (j :: w)
  rw [word, Function.comp_apply, hlin _ ((h.letters j).maps h.zero)] at hval
  exact hn' hval

end HolomorphicOverlaps
