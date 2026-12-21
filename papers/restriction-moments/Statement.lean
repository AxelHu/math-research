import RestrictionMoments

/-!
# Checked endpoints

The upper bound starts with a quantitative dictionary of ratios on
the signed frequency set. The Lorentz hypothesis is the distribution
function formulation on every finite set, sampled at logarithmic scale.
The exponent of the bin cost is `v+1`, with arbitrary `v > 0`.
The alphabet `A` gives the choices in each slope coordinate.
The sampling set `B` may be any finite set of reals, and `G` is
the finite set of forbidden differences of size indices.
-/

open RestrictionMoments Finset MeasureTheory Filter SemigroupLimits
open scoped Classical RealInnerProductSpace

noncomputable section

example {I : Type*} (μ : I → Measure Point) [∀ i, IsProbabilityMeasure (μ i)]
    {K ρ ε : ℝ} {S : Set ℤ} {D : ℕ}
    (hr : 0 < ρ) (hK : 1 ≤ K) (hμ : ∀ i, Lorentz (μ i) ρ K)
    (hS : ∀ k ∈ S, 0 < k) (hD : Dictionaries S D) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (i : I) (s : Finset ℤ), (s : Set ℤ) ⊆ S → s.card ≤ N →
      (∑ k ∈ s, ‖∫ x, (fourier k : Wave) x ∂μ i‖ ^ 2) ≤
        (ρ+ε) * Real.log (Real.log N) :=
  quantitative_restriction μ hr hK hμ hS hD hε

example {I : Type*} (μ : I → Measure Point) [∀ i, IsProbabilityMeasure (μ i)]
    {K ρ ε : ℝ} {S : Set ℤ} {D r : ℕ} {A C : ℝ}
    (hr : 0 < ρ) (hK : 1 ≤ K) (hμ : ∀ i, Lorentz (μ i) ρ K)
    (hS : ∀ k ∈ S, 0 < k) (hD : Dictionaries S D) (hC : 0 < C)
    (hg : CountBound S r C) (he : CriticalCap μ r A) (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ (i : I) (s : Finset ℤ), (s : Set ℤ) ⊆ S → s.card ≤ N →
      (∑ k ∈ s, ‖∫ x, (fourier k : Wave) x ∂μ i‖ ^ 2) ≤
        (min ρ (r*C*A^2)+ε) * Real.log (Real.log N) :=
  critical_restriction μ hr hK hμ hS hD hC hg he hε

example {J : Type*} {p : J → ℕ} {u : Finset J} {I : Type*} (μ : I → Measure Point) [∀ i, IsProbabilityMeasure (μ i)]
    {K ρ ε A : ℝ} {D : ℕ}
    (hr : 0 < ρ) (hK : 1 ≤ K) (hμ : ∀ i, Lorentz (μ i) ρ K)
    (hp : ∀ j ∈ u, 1 < p j) (hD : Dictionaries (generated p u) D)
    (he : CriticalCap μ u.card A) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (i : I) (s : Finset ℤ),
      (s : Set ℤ) ⊆ generated p u → s.card ≤ N →
      (∑ k ∈ s, ‖∫ x, (fourier k : Wave) x ∂μ i‖ ^ 2) ≤
        (min ρ (u.card * semigroupConstant p u * A^2)+ε) * Real.log (Real.log N) :=
  semigroup_restriction μ hr hK hμ hp hD he hε

section

variable {J E I : Type*} [Fintype J] [Fintype E] [Fintype I]
    {A B : Finset ℝ} {x : E → Space J} {a W : E → ℝ} {b c : I → ℝ}
    {T M v : ℝ} {q : ℕ}

example (p : Table A x a W T M) (hB : 0 < B.card) (i : E) (n : ℕ) :
    (∑ u : J → B, mass (shifted x a (sample u)) W (shifted x a (sample u) i) ^ n) ≤
      (Fintype.card (J → B) : ℝ) * (((A.card : ℝ)^n * M) + T/B.card)^n :=
  p.anchored hB i n

example (p : Table A x a W T M) (hB : 0 < B.card)
    (hT : 0 < T) (hv : 0 < v) (hq : v ≤ (q : ℝ)) :
    (∑ u : J → B, realPowerSum (shifted x a (sample u)) W (v+1)) ≤
      (Fintype.card (J → B) : ℝ) * binConstant A.card q v *
        ((∑ i, W i ^ (v+1)) + T * (T / B.card)^v) :=
  p.real_bound hB hT hv hq

example (P : Table A x a W T M) (G : Finset ℝ)
    (hG : 2 * (Fintype.card J * (Fintype.card J * G.card)) < B.card)
    (hx : ∀ i, x i ≠ 0) (hT : 0 < T)
    (s : Finset ℝ) (p : ℝ → ℝ) (hp : ∀ i, 0 ≤ p i)
    {d : ℝ} (hd : 0 < d) (hv : 0 < v) (hq : v ≤ (q : ℝ)) :
    ∃ u : J → B, Spaced G u ∧
      (∑ t ∈ s, (p t + mass (shifted x a (sample u)) W t)^(v+1)) ≤
        (∑ t ∈ s, p t ^ (v+1)) + 2 * extraCost s p W A.card B.card q d T v :=
  P.overlay_choice G hG hx hT s p hp hd hv hq

example (a : E → ℝ) (G : Finset ℝ)
    (hG : 2 * (Fintype.card J * (Fintype.card J * G.card)) < B.card)
    (hA : 0 < A.card) (hx : Function.Injective x)
    (hg : ∀ e j, x e j ∈ A) (hc : Function.Injective c)
    (hW : ∀ e, 0 ≤ W e) (hb : ∀ i, 0 ≤ b i)
    (hT : 0 < (∑ e, W e) * ∑ i, b i) (hv : 0 < v) (hq : v ≤ (q : ℝ)) :
    ∃ u : J → B, Spaced G u ∧ layerPower u x a c W b v ≤
      2 * (binConstant A.card q v *
        ((∑ e, W e ^ (v+1)) * (∑ i, b i ^ (v+1)) +
          ((∑ e, W e) * ∑ i, b i) * (((∑ e, W e) * ∑ i, b i) / B.card)^v)) :=
  packet_choice a G hG hA hx hg hc hW hb hT hv hq

example (a : E → ℝ) (G : Finset ℝ)
    (hG : 2 * (Fintype.card J * (Fintype.card J * G.card)) < B.card)
    (hx : Function.Injective x) (hc : Function.Injective c)
    (hW : ∀ e, 0 ≤ W e) (hb : ∀ i, 0 ≤ b i) (hv : 0 < v) :
    ∃ u : J → B, Spaced G u ∧ layerPower u x a c W b v ≤
      (∑ e, W e ^ (v+1)) * (∑ i, b i ^ (v+1)) +
        2 * (((∑ e, W e) * ∑ i, b i) * cost ((∑ e, W e) * ∑ i, b i) B.card v) :=
  first_choice a G hG hx hc hW hb hv

end

example {I W : Type*} [Fintype I] [Fintype W]
    {a : W → I → ℤ} {v : W → ℝ} {M : ℕ}
    (ha : ∀ i, RestrictionMoments.Reduced (a i)) (hv : ∀ i, 0 ≤ v i)
    (hM : ∀ k, (fibre (frequency a) k).card ≤ M) :
    ∃ b : W → W, (∀ i, frequency a (b i) = frequency a i) ∧ (∀ i, v i ≤ v (b i)) ∧
      (∀ i j, frequency a i = frequency a j → b i = b j) ∧
      (∑ k ∈ univ.image (frequency a),
          (∑ j ∈ fibre (frequency a) k, remainder a v b j)^2) ≤
        (M : ℝ) * ∑ i, collision a v i :=
  representative_bound ha hv hM

#print axioms RestrictionMoments.perfect_count
#print axioms RestrictionMoments.signed_moment
#print axioms RestrictionMoments.dictionaries_haar
#print axioms RestrictionMoments.Lorentz.power_spectrum
#print axioms RestrictionMoments.restriction_power
#print axioms RestrictionMoments.recursive_sharp
#print axioms RestrictionMoments.quantitative_restriction
#print axioms RestrictionMoments.critical_restriction
#print axioms RestrictionMoments.simplex_count
#print axioms RestrictionMoments.semigroup_restriction
#print axioms RestrictionMoments.cross_budget
#print axioms RestrictionMoments.Table.overlay_choice
#print axioms RestrictionMoments.grid_card
#print axioms RestrictionMoments.Ensemble.high_degree
#print axioms RestrictionMoments.Table.anchored
#print axioms RestrictionMoments.Table.real_bound
#print axioms RestrictionMoments.low_degree
#print axioms RestrictionMoments.many_spaced
#print axioms RestrictionMoments.packet_choice
#print axioms RestrictionMoments.first_choice
#print axioms RestrictionMoments.Matched.same_class
#print axioms RestrictionMoments.representative_bound

end
