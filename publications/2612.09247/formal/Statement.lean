import IsolatedClusters

/-!
Independent signature checks. The planar test spells out the digit rule,
the four maps, the Euclidean distance and the lower covering quantifiers.
The tests do not supply the analytic, separation or annulus hypotheses.
-/

open IsolatedClusters
open scoped Classical

namespace CheckIsolatedClusters

theorem analytic_plane :
    ∃ k : ℕ → ℕ, k 0 = 10 ∧ (∀ j, k (j + 1) = 6 * k j + 6) ∧
    let r : ℝ := 1 / 1024
    let mark : ℕ → Prop := fun l => ∃ j, l = k j ∨ (j ≠ 0 ∧ l = 2 * k j - 1)
    let ξ : ℝ := 1 - (1 - r) * ∑' n : ℕ, r ^ n * (if mark n then 1 else 0)
    let Q : ℝ × ℝ → ℝ := fun z => (z.1 - ξ) ^ 3 / (1 + (z.1 - ξ) ^ 2) + z.2
    let A : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun i z =>
      (r * z.1 + (1 - r) * i, r ^ 6 * z.2)
    let B : ℝ → (ℝ × ℝ) → (ℝ × ℝ) := fun c z =>
      (c - r ^ 4 * Q z, (1 - r) * r + r ^ 4 * (z.1 - ξ))
    let maps : Set ((ℝ × ℝ) → (ℝ × ℝ)) := {A 0, A 1, B r, B (1 / 2)}
    let cover : Set (ℝ × ℝ) → Set (ℝ × ℝ) := fun S =>
      A 0 '' S ∪ A 1 '' S ∪ B r '' S ∪ B (1 / 2) '' S
    let d : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun x y =>
      Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2)
    ∃ K : Set (ℝ × ℝ), Irrational ξ ∧ maps.ncard = 4 ∧
      IsCompact K ∧ K.Nontrivial ∧ K = cover K ∧
      (∀ S : Set (ℝ × ℝ), IsCompact S → S.Nonempty → S = cover S → S = K) ∧
      maps.Pairwise (fun f g => Disjoint (f '' K) (g '' K)) ∧
      (∀ f ∈ maps, Function.Surjective f ∧ (∀ x, AnalyticAt ℝ f x) ∧
        ContDiff ℝ 1 f ∧
        (∀ x y v, d (fderiv ℝ f x v) (fderiv ℝ f y v) ≤ 3 * r ^ 4 * d x y * d v 0) ∧
        (∀ x y, d x y ≤ 2 ^ 61 * d (f x) (f y) ∧ d (f x) (f y) ≤ d x y / 4) ∧
        ∃ g, Function.LeftInverse g f ∧ Function.RightInverse g f ∧
          ∀ z, AnalyticAt ℝ g z) ∧
      (¬ Uniform K d) ∧ lowerDimension K d = 0 ∧
      ∀ s c ε : ℝ, 0 < s → 0 < c → 0 < ε →
        ∃ z ∈ K, ∃ R ρ : ℝ, 0 < ρ ∧ ρ < R ∧ R < ε ∧
          (∀ x ∈ K, d z x ≤ R → d z x < ρ) ∧ 1 < c * (R / ρ) ^ s := by
  refine ⟨SparseMarkers.k, rfl, SparseMarkers.ks, ?_⟩
  have e : SparseMarkers.ξ 0 = 1 - (1 - SparseMarkers.r) *
      ∑' n : ℕ, SparseMarkers.r ^ n * (if SparseMarkers.Mark n then 1 else 0) := by
    simp only [SparseMarkers.ξ, SparseMarkers.deficit, SparseMarkers.bit, Nat.zero_add]
  dsimp only
  unfold SparseMarkers.Mark SparseMarkers.h SparseMarkers.r at e
  rw [← e]
  obtain ⟨hi, hn, hk, hnt, he, hu, hs, hg, hw, hnu, hl⟩ := planar
  refine ⟨SparseMarkers.K, hi, hn, hk, hnt, he, hu, hs, hg, hnu, hl, ?_⟩
  intro s c ε hpos hc hε
  let L := (1 / c) ^ s⁻¹
  have hL : 0 < L := Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨_, _, z, R, ρ, hρ, hlt, hR, hr, hw'⟩ := hw L ε hL hε
  refine ⟨z, hw'.centre, R, ρ, hρ, hlt, hR, hw'.annulus Plane.coordinate, ?_⟩
  have hgt := Real.rpow_lt_rpow hL.le ((lt_div_iff₀ hρ).mpr hr) hpos
  unfold L at hgt
  rw [Real.rpow_inv_rpow (by positivity) hpos.ne'] at hgt
  simpa only [mul_comm] using (div_lt_iff₀ hc).mp hgt

example : Windows PowerCrust.K PowerCrust.eu Prod.fst ∧
    (¬ Uniform PowerCrust.K PowerCrust.eu) ∧ lowerDimension PowerCrust.K PowerCrust.eu = 0 :=
  spatial.2.2.2.2.2.2

example : Windows Staircase.K Staircase.eu Prod.fst ∧
    (¬ Uniform Staircase.K Staircase.eu) ∧ lowerDimension Staircase.K Staircase.eu = 0 ∧
    quasiLowerDimension Staircase.K Staircase.eu = 0 ∧
    ∀ θ : ℝ, 3 / 4 ≤ θ → θ < 1 → lowerSpectrum Staircase.K Staircase.eu θ = 0 :=
  finite_regularity.2.2.2.2.2.2.2.2.2

/-- Same explicit invariant set as in planar, now with the radii and distance
expanded. The interior of the inner ball and the boundary of the outer
ball are handled in the directions stated in the manuscript. -/
theorem exact_planar_scales (j : ℕ) :
    let R : ℝ := (1 / 1024 : ℝ) ^ (8 * SparseMarkers.k j + 7)
    let ρ : ℝ := (1 / 4 : ℝ) ^ (3 ^ j : ℕ) * R
    let d : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun x y =>
      Real.sqrt ((x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2)
    0 < ρ ∧ ρ < R ∧
    Real.log (R / ρ) = Real.log 4 *
      ((5 * (Real.log (1 / R) / Real.log 1024) + 13) / 448) ^ (Real.log 3 / Real.log 6) ∧
    (0 : ℝ × ℝ) ∈ SparseMarkers.K ∧ ∃ z ∈ SparseMarkers.K, R < d z 0 ∧
      ∀ y ∈ SparseMarkers.K, d z y ≤ R → d z y < ρ :=
  Plane.explicit_annuli j

#print axioms exact_planar_scales
#check Plane.exponent_bounds
#check Plane.limits
#check Plane.misses_fixed_power
#check Plane.log_outer
#check Plane.log_ratio

#print axioms analytic_plane
#check SmoothCounterexample.example_in_the_plane
#check AnalyticCounterexample.three_space
#check AnalyticPlane.two_space
#check finite_regularity
#check spatial
#check planar

end CheckIsolatedClusters
