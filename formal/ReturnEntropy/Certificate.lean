import ReturnEntropy.Bands
import ReturnEntropy.Orbit
import ReturnEntropy.Order

/-! The polygon and arithmetic estimates are inputs. The same constants
must work for all starting points, all sizes and all heights. -/
noncomputable section
namespace ReturnEntropy

open Real MeasureTheory Filter

structure Parameters (σ γ : ℝ) where
  K : ℝ
  V : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  base : ℝ
  error : ℝ
  K_large : 1 ≤ K
  V_large : 1 ≤ V
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  hd : 0 ≤ d
  hbase : 0 ≤ base
  herr : 0 ≤ error
  small : bandRatio σ γ K V a b c d < 1

variable {p q : ℕ} {σ γ : ℝ}

namespace Parameters

variable (P : Parameters σ γ)

def factor := bandRatio σ γ P.K P.V P.a P.b P.c P.d

def heightBound := (P.base + P.error) / (1 - P.factor)

def constant := P.heightBound + tailFactor γ * P.heightBound + P.error

theorem heightBound_nonneg : 0 ≤ P.heightBound :=
  div_nonneg (add_nonneg P.hbase P.herr) (sub_nonneg.mpr P.small.le)

theorem constant_nonneg (hg : γ < 1) : 0 ≤ P.constant :=
  add_nonneg (add_nonneg P.heightBound_nonneg
    (mul_nonneg (tailFactor_pos hg).le P.heightBound_nonneg)) P.herr

/-- An orbit needs a bound near the base and at the boundary of the square.
In the intermediate range the scale recurrence takes over. -/
def bandData (D N : ℝ) (M : ℝ → ℝ) :=
  (∀ y, 1 ≤ y → 0 ≤ M y ∧ M y ≤ 1) ∧
  ∀ y, 1 ≤ y → M y ≤ P.base * profile D N σ γ y ∨
    ∃ h : ℝ, P.K ≤ h ∧ y = 2*h ∧
    M (2*h) ≤ M h + P.a * M (3*h) + P.b * M (h/P.K) + P.c * M (P.V*h) +
      P.d * shells M (P.V*h) / P.V + P.error * profile D N σ γ (2*h)

theorem control {D N : ℝ} {M : ℝ → ℝ}
    (hd : 0 ≤ D) (hn : 0 < N) (hs : 0 ≤ σ) (hsg : σ ≤ γ) (hg : γ < 1)
    (input : P.bandData D N M) :
    ∀ x, 1 ≤ x → M x ≤ P.heightBound * profile D N σ γ x := by
  have lf : 0 ≤ P.factor := by
    have hk : 0 < P.K := lt_of_lt_of_le zero_lt_one P.K_large
    have hv : 0 < P.V := lt_of_lt_of_le zero_lt_one P.V_large
    have a := P.ha
    have b := P.hb
    have c := P.hc
    have d := P.hd
    have t := tailFactor_pos hg
    unfold factor bandRatio
    positivity
  refine absorb_bands hd hn hs hsg P.hbase lf P.herr P.small input.1 ?_
  intro S hS bound y hy
  rcases input.2 y hy with u | ⟨h, hh, rfl, u⟩
  · exact Or.inl u
  exact Or.inr (band_estimate hd hn hsg hg P.K_large P.V_large P.ha P.hb P.hc
    P.hd hS hh (fun x hx => (input.1 x hx).1) bound u)

def polygonEstimates (p q : ℕ) : Prop :=
  ∀ (x : UnitAddCircle) (N : ℕ), 0 < N →
    let D := orbitMean p q N (fun z => ‖z‖^2) x
    ∃ M : ℝ → ℝ, P.bandData D N M ∧
      ∀ n : ℝ, 1 ≤ n → orbitMean p q N (far n) x ≤
        M n + shells M n + P.error * profile D N σ γ n

theorem square_of_bands (hs : 0 ≤ σ) (hsg : σ ≤ γ) (hg : γ < 1)
    (input : P.polygonEstimates p q) :
    squareLaw p q σ γ P.constant := by
  intro x N hn n large
  let D := orbitMean p q N (fun z => ‖z‖^2) x
  have hd : 0 ≤ D := by
    unfold D orbitMean
    exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  obtain ⟨M, data, target⟩ := input x N hn
  have hN : 0 < (N : ℝ) := by exact_mod_cast hn
  have bound := P.control hd hN hs hsg hg data
  have h := sum_shells hd hN hsg hg large P.heightBound_nonneg
    (fun z hz => (data.1 z hz).1) bound
  refine (target n large).trans ((add_le_add_left (add_le_add (bound n large) h) _).trans ?_)
  unfold constant profile D
  exact le_of_eq (by ring)

theorem tail_from_bands {μ : Measure UnitAddCircle} [IsProbabilityMeasure μ] {a D : ℝ}
    (pos : 2 ≤ p) (hp : Invariant p μ) (hq : Invariant q μ)
    (hs : 0 < σ) (hsg : σ ≤ γ) (hg : γ < 1)
    (input : P.polygonEstimates p q)
    (ha : σ < a) (hd : 0 ≤ D)
    (near : ∀ᶠ d : ℕ in atTop, ∃ k : ℕ, 0 < k ∧
      (k : ℝ) ≤ exp d ∧ 1 - ‖coefficient μ k‖ ≤ D * (d : ℝ)^(-a)) :
    (∀ᵐ x ∂μ, x ∈ rationalPoints) ∧
    ∀ᶠ d : ℕ in atTop, μ.real (outsideGrids d) ≤
      tailConstant σ a P.constant D * (d : ℝ)^(σ-a) := by
  have h := concentration_of_square (hs.trans_le hsg) (P.square_of_bands hs.le hsg hg input)
  exact ⟨dyadic_fourier pos hp hq h (P.constant_nonneg hg) hs.le ha hd near,
    denominator_tail pos hp hq h (P.constant_nonneg hg) hs.le ha hd near⟩

end Parameters
end ReturnEntropy
