import DerivativeDecay.Cylinders

/-!
# A conditional bound with a polynomial prefactor

The Euclidean frequency B and the radius Ω of the full symbolic tree
are separate. For a Hölder metric one takes Ω = B^δ. The cylinder
radius σ is fixed once the Euclidean tolerance u is fixed. Each
cylinder of normalized radius between aσ and σ supplies one test.
-/

namespace DerivativeDecay

noncomputable section

variable {X J E : Type*} [Fintype J] [Nonempty J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]


open MeasureTheory

namespace Tree

theorem cutoff_mass {ρ p σ Ω : ℝ} {d : ℕ}
    (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hσ : 0 < σ) (hΩ : σ ≤ Ω) (hd : ρ ^ d ≤ p) :
    ∃ k : ℕ, ρ ^ k * Ω ≤ σ ∧ (ρ * σ / Ω) ^ d ≤ p ^ k := by
  have hΩ' := hσ.trans_le hΩ
  have hex := exists_depth hσ hΩ' hρ.2
  let k := Nat.find hex
  refine ⟨k, Nat.find_spec hex, ?_⟩
  have h : ρ * σ / Ω ≤ ρ ^ k := by
    rw [div_le_iff₀ hΩ']
    cases hk : k with
    | zero =>
      rw [pow_zero, one_mul]
      exact (mul_le_of_le_one_left hσ.le hρ.2.le).trans hΩ
    | succ l =>
      have hl : σ < ρ ^ l * Ω := lt_of_not_ge
        (Nat.find_min hex (show l < k by rw [hk]; exact Nat.lt_succ_self _))
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left hl.le hρ.1.le
  refine (pow_le_pow_left₀ (div_nonneg (mul_nonneg hρ.1.le hσ.le) hΩ'.le) h d).trans ?_
  rw [← pow_mul, Nat.mul_comm, pow_mul]
  exact pow_le_pow_left₀ (pow_nonneg hρ.1.le _) hd _

end Tree

namespace Block

variable [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {T : Block X J E} {s : Scale X} {A L B G R u p c ε ρ a Ω σ t q : ℝ}
  {Y K V : Type*} [Fintype Y] [Fintype K] [NormedAddCommGroup V] [NormedSpace ℝ V]
  {N d j : ℕ} {D : X → ℝ} {F : X → E}

/-- A transfer estimate for every tree at the given scale. The only
differential information required is local to the sampled segments.
The last two hypotheses compare weights and terminal densities after
a common prefix. -/
theorem high_frequency
    (P₀ : T.Stationary μ) (Z : Tree μ s q ρ a Ω)
    (hσ : σ ∈ Set.Ioc (0 : ℝ) 1) (hΩ : σ ≤ Ω) (hd' : ρ ^ d ≤ q)
    (hB : 0 < B) (hR : 0 ≤ R) (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hp : p ∈ Set.Ioc (0 : ℝ) 1) (hp' : ∀ x i, p ≤ T.p x i)
    (hb : (Fintype.card K : ℝ) *
      (G * (4 * u + 20 * u * (1 + u ^ 2) + R * u)) ^ 2 < 1 / 4)
    (W : (T.words (N + 1)).Regular s A L (u ^ 2))
    (hj : (4 + 6 * (L + 3)) * (ρ ^ j * σ) ≤ jensenLoss p u (N + 1) / 2)
    (ht : t ∈ Set.Ioc (0 : ℝ) (1 / 2)) (ht' : t ≤ jensenLoss p u (N + 1) / 2)
    (ht'' : t ≤ a ^ j * (a * σ))
    (tests : ∀ z i, Z.rad z i ∈ Set.Icc (a * σ) σ →
      ∃ U : (T.words (N + 1)).LinearTests (Z.cyl z i) Y K V B (G * B / u),
        Nonempty (Charts U (R * B ^ 2)) ∧ ∀ y, ‖U.displacement y‖ ≤ u / B)
    (hc : 0 < c) (hD : ∀ x, D x ∈ Set.Icc c 1)
    (hd : ∀ x y, s.d x y ≤ 1 → |D x - D y| ≤ L * s.d x y)
    (hF : ∀ x, ‖F x‖ ≤ 1)
    (hf : ∀ x y, s.d x y ≤ 1 → ‖F x - F y‖ ≤ L * s.d x y)
    (n l : ℕ)
    (hw : ∀ x y (v : Fin n → J) j,
      |(T.words l).p ((T.words n).pre v y) j - (T.words l).p ((T.words n).pre v x) j| ≤
        ε * (T.words l).p ((T.words n).pre v x) j)
    (hv : ∀ x y (v : Fin n → J) j,
      |D ((T.words l).pre j ((T.words n).pre v y)) -
        D ((T.words l).pre j ((T.words n).pre v x))| ≤ ε)
    (x y : X) :
    ‖((T.words (n + l)).average D y)⁻¹ •
      T.coupled.twist^[n + l] (terminal D F) (x,y)‖ ≤
      (Real.sqrt ((1 + A) ^ 2 * (1 - q ^ j * (t / 25)) ^ (l / (N + 1)) / (ρ * σ / Ω) ^ d) +
        2 * ε) / c ∧
    1 - q ^ j * (t / 25) ∈ Set.Ico (0 : ℝ) 1 := by
  obtain ⟨k, cut, hmass⟩ := Tree.cutoff_mass Z.shrink hσ.1 hΩ hd'
  letI := (Z.finite_parents cut).fintype
  have S := Z.stopping cut hΩ hσ.2 W.lip hj ht ht' ht''
  have S' : Stopping s (Z.partition cut) L (jensenLoss p u (N + 1))
      ((ρ * σ / Ω) ^ d) (q ^ j) t := by
    have hρ := Z.shrink.1
    have hσ' := hσ.1
    have ho := hσ.1.trans_le hΩ
    exact { S with floor := by positivity
                   mass := fun i => hmass.trans (S.mass i) }
  have hpick (i : Set.range (Z.parent cut)) :
      ∃ U : (T.words (N + 1)).LinearTests ((Z.partition cut).cell i) Y K V B (G * B / u),
        Nonempty (Charts U (R * B ^ 2)) ∧ ∀ y, ‖U.displacement y‖ ≤ u / B := by
    obtain ⟨_, z, rfl⟩ := i
    exact tests z (Z.depth cut z) ⟨Z.hit_lower cut hΩ z, Z.hit cut z⟩
  choose U hU using hpick
  exact conditional_derivative_decay P₀ hB hR hu hp hp' hb W S' U
    (fun i => Classical.choice (hU i).1) (fun i => (hU i).2) hc hD hd hF hf n l hw hv x y


end Block

end
end DerivativeDecay
