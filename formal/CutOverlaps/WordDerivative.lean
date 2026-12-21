import CutOverlaps.RegularDiscs

/-! Derivatives of actual word maps, in their original order.
The suffix of a word sends the whole enlargement into itself. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Components

variable {A 𝕜 : Type*} [NontriviallyNormedField 𝕜]
    {g : A → 𝕜 → 𝕜} {I J K : Set 𝕜}

omit [NontriviallyNormedField 𝕜] in
theorem compose_invariant (forward : ∀ a, MapsTo (g a) K K)
    (n : ℕ) (w : Path A) : MapsTo (composeMaps g n w) K K := by
  induction n with
  | zero => exact mapsTo_id _
  | succ n ih => exact ih.comp (forward (w n))

omit [NontriviallyNormedField 𝕜] in
theorem compose_first (g : A → 𝕜 → 𝕜) (n : ℕ) (w : Path A) :
    composeMaps g (n+1) w = g (w 0) ∘ composeMaps g n (shift 1 w) := by
  induction n with
  | zero => simp [composeMaps]
  | succ n ih =>
    rw [composeMaps,ih,composeMaps]
    simp [Function.comp_assoc,shift]

namespace RegularSystem

variable (r : RegularSystem g I J)

include r in
theorem stays (n : ℕ) (w : Path A) : MapsTo (composeMaps g n w) J J :=
  compose_invariant (fun a _ hx => r.sub (r.forward a hx)) n w

include r in
theorem differentiable (a : A) {z : 𝕜} (hz : z ∈ J) :
    DifferentiableAt 𝕜 (g a) z := by
  obtain ⟨_,_,h⟩ := r.regular a z hz
  exact h.hasDerivAt.differentiableAt

include r in
theorem word_diff (n : ℕ) (w : Path A) {z : 𝕜} (hz : z ∈ J) :
    DifferentiableAt 𝕜 (composeMaps g n w) z := by
  induction n generalizing z with
  | zero => exact differentiableAt_id
  | succ n ih => exact (ih (r.sub (r.forward (w n) hz))).comp z (r.differentiable _ hz)

include r in
theorem derivative_first (n : ℕ) (w : Path A) {z : 𝕜} (hz : z ∈ J) :
    deriv (composeMaps g (n+1) w) z =
      deriv (g (w 0)) (composeMaps g n (shift 1 w) z) * deriv (composeMaps g n (shift 1 w)) z := by
  rw [compose_first,deriv_comp z (r.differentiable _ (r.stays _ _ hz)) (r.word_diff _ _ hz)]

include r in
theorem derivative_max {M : ℝ} (up : ∀ a, ∀ z ∈ J, ‖deriv (g a) z‖ ≤ M)
    (n : ℕ) (w : Path A) {z : 𝕜} (hz : z ∈ J) :
    ‖deriv (composeMaps g n w) z‖ ≤ M^n := by
  induction n generalizing w with
  | zero => simp [composeMaps]
  | succ n ih =>
    rw [r.derivative_first n w hz,norm_mul,pow_succ']
    have bound := up (w 0) _ (r.stays n (shift 1 w) hz)
    exact mul_le_mul bound (ih _) (norm_nonneg _) ((norm_nonneg _).trans bound)

end RegularSystem
end CutOverlaps.Components
