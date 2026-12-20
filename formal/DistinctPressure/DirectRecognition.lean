import DistinctPressure.DirectTangent

/-!
Detect the coefficient increments by ordinary derivatives at a single
base point. Both the order and the estimate are uniform over the base set.
-/

noncomputable section

open Set

namespace DistinctPressure

variable {K : Set ℝ} {I J : Type*} [Fintype I] [Fintype J]

/-- Monomial vector fields pulled back to the base set. -/
def markerField (a : I → MarkerChart K) (d : J → ℕ) (z : I × J) (x : K) : ℝ :=
  (a z.1).C x ^ d z.2 / deriv (a z.1).C x

/-- A finite order with noise-to-coefficient control in the supremum norm.
The bound is simultaneous in the base point and the two coefficient arrays. -/
def JetRecognition (a : I → MarkerChart K) (d : J → ℕ) (l : List I) : Prop :=
  ∃ (N : ℕ) (r : ℝ), 0 < r ∧ ∀ x ∈ K, ∀ p q : I × J → ℝ, ‖p‖ < r → ‖q‖ < r →
    ∀ ε : ℝ, (∀ j ≤ N,
      ‖iteratedDeriv j (fun t => markerProduct a d l (t, q)) x -
       iteratedDeriv j (fun t => markerProduct a d l (t, p)) x‖ ≤ ε) →
      ‖q - p‖ ≤ ε / r

theorem marker_jet_recognition (hk : IsCompact K) (hc : IsPreconnected K)
    (a : I → MarkerChart K) (d : J → ℕ) (l : List I)
    (hl : l.Nodup) (hall : ∀ i, i ∈ l)
    (hi : LinearIndependent ℝ (markerField a d)) : JetRecognition a d l := by
  have hn (u : I × J → ℝ) (hu : u ≠ 0) :
      ∃ t ∈ K, direction (0, u) (markerProduct a d l) (t, 0) ≠ 0 := by
    by_contra! h
    apply hu
    have hz : ∑ z, u z • markerField a d z = 0 := by
      ext x
      rw [Finset.sum_apply]
      simpa [markerField] using ((markerProduct_direction a d u l hl hall x.property).symm.trans
        (h x x.property))
    exact funext (Fintype.linearIndependent_iff.mp hi u hz)
  obtain ⟨N, r, hr, h⟩ := uniform_analytic_jets hk hc
    (fun _ hx => markerProduct_analytic a d l hx) hn
  refine ⟨N, r, hr, ?_⟩
  intro x hx p q hp hq ε he
  obtain ⟨j, hj, hb⟩ := h x hx p q hp hq
  rw [le_div_iff₀ hr, mul_comm]
  exact hb.trans (he j hj)

end DistinctPressure
