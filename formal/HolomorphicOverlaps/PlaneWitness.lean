import HolomorphicOverlaps.PlaneSecants

/-!
# Using only the representative errors on witnessed transitions
-/

noncomputable section
namespace HolomorphicOverlaps
open AnalyticOverlaps.Field AnalyticOverlaps.Guard Set Metric Filter Topology

variable {U X Y : Type*} {D L : Set ℂ} {A : U → ℂ → ℂ} {S : X → ℂ → ℂ}
  {R : Y → ℂ → ℂ} {f : U → PartialEquiv Y X} {ε B : ℝ}

structure Witness (D L : Set ℂ) (A : U → ℂ → ℂ) (f : U → PartialEquiv Y X)
    (S : X → ℂ → ℂ) (R : Y → ℂ → ℂ) (ε : ℝ) : Prop where
  guarded : ∀ y, MapsTo (R y) D L
  nonneg : 0 ≤ ε
  edge : ∀ u y, y ∈ (f u).source → ∀ z ∈ D,
    ‖S (f u y) (A u z) - A u (R y z)‖ ≤ ε

variable {I : Type*} [Fintype I] [DecidableEq I] [DecidableEq U] {w₀ : I → ℝ}
  {E : I → Prop} {C N : Cut I}

structure Representatives (T : Transition w₀ E C N U) (D L : Set ℂ)
    (A : U → ℂ → ℂ) (S R P Q : I → ℂ → ℂ) (ε : ℝ) : Prop where
  nonneg : 0 ≤ ε
  actual : ∀ i, E i → MapsTo (Q i) D L
  exact_step : ∀ i, E i → ∀ z ∈ D, P i (A (T.symbol i) z) = A (T.symbol i) (Q i z)
  input : ∀ i, E i → ∀ z ∈ D, ‖S (C.label i) z - P i z‖ ≤ ε
  output : ∀ i, E i → ∀ z ∈ D, ‖R (N.label i) z - Q i z‖ ≤ ε

variable {T : Transition w₀ E C N U} {S R P Q : I → ℂ → ℂ}

theorem Representatives.witness (h : Representatives T D L A S R P Q ε)
    (hs : Secants L A B) (hm : ∀ u, MapsTo (A u) D D) (hr : ∀ y, MapsTo (R y) D L)
    (f : U → PartialEquiv I I) (hf : T.Supported f) :
    Witness D L A f S R ((1 + B) * ε) := by
  have hB := hs.positive
  refine ⟨hr, mul_nonneg (by positivity) h.nonneg, ?_⟩
  intro u y hy z hz
  obtain ⟨i, hi, hsym, hout, hin⟩ := hf u y hy
  have h₁ := h.input i hi _ (hm u hz)
  have h₂ := hs.upper u _ (hr y hz) _ (h.actual i hi hz)
  have h₃ := h.output i hi z hz
  have he := h.exact_step i hi z hz
  rw [hsym] at he
  rw [hin, he] at h₁
  rw [hout] at h₃
  have h₄ := h₂.trans (mul_le_mul_of_nonneg_left h₃ hB.le)
  rw [norm_sub_rev] at h₄
  rw [add_mul, one_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h₁ h₄)

end HolomorphicOverlaps
