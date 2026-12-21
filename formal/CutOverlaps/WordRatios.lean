import CutOverlaps.DistortionData

/-! Exponential relative distortion for derivatives and actual
secants, uniformly over every word. The bound tends to zero
linearly with the distance between evaluation points. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Distortion.Data
open Components

variable {A 𝕜 : Type*} [RCLike 𝕜] {g : A → 𝕜 → 𝕜} {Z : Set 𝕜}
    (s : Data g Z) {x y : 𝕜}

def rate := s.C^2 / (1-s.ρ)

theorem rate_nonneg : 0 ≤ s.rate :=
  div_nonneg (sq_nonneg _) (sub_nonneg.mpr s.small.2.le)

theorem payment (a : A) (hx : x ∈ Z) (hy : y ∈ Z) :
    s.rate * dist (g a y) (g a x) + s.C^2 * dist y x ≤ s.rate * dist y x := by
  have step := mul_le_mul_of_nonneg_left (s.step a x hx y hy).contracts s.rate_nonneg
  have eq : s.rate * (1-s.ρ) = s.C^2 := div_mul_cancel₀ _ (sub_pos.mpr s.small.2).ne'
  linarith only [step,congrArg (· * dist y x) eq]

include s in
theorem derivative (n : ℕ) (w : Path A) (hx : x ∈ Z) :
    DifferentiableAt 𝕜 (composeMaps g n w) x := by
  induction n generalizing x with
  | zero => exact differentiableAt_id
  | succ n ih => exact (ih (s.forward (w n) hx)).comp _ (s.diff (w n) x hx)

theorem all_words (n : ℕ) (w : Path A) (hx : x ∈ Z) (hy : y ∈ Z) :
    Pair (dslope (composeMaps g n w) x y) (deriv (composeMaps g n w) x)
      (s.rate * dist y x) ∧
    Pair (deriv (composeMaps g n w) y) (deriv (composeMaps g n w) x)
      (s.rate * dist y x) := by
  induction n generalizing x y with
  | zero =>
    simp only [composeMaps,identity,deriv_id]
    exact ⟨Pair.same _ (mul_nonneg s.rate_nonneg dist_nonneg),
      Pair.same _ (mul_nonneg s.rate_nonneg dist_nonneg)⟩
  | succ n ih =>
    let a := w n
    have dx := s.derivative n w (s.forward a hx)
    have dy := s.derivative n w (s.forward a hy)
    obtain ⟨u,v⟩ := ih (s.forward a hx) (s.forward a hy)
    obtain ⟨p,q⟩ := (s.step a x hx y hy).relative (zero_le_one.trans s.big)
      (s.step a x hx x hx) (s.step a y hy y hy)
    rw [composeMaps,chain dx (s.diff a x hx),deriv_comp x dx (s.diff a x hx),
      deriv_comp y dy (s.diff a y hy)]
    exact ⟨(u.mul p).mono (s.payment a hx hy),(v.mul q).mono (s.payment a hx hy)⟩

theorem derivative_lower (n : ℕ) (w : Path A) (hx : x ∈ Z) :
    1 ≤ s.C^n * ‖deriv (composeMaps g n w) x‖ := by
  induction n generalizing x with
  | zero => simp [composeMaps]
  | succ n ih =>
    have step := (s.step (w n) x hx x hx).minimum
    have old := ih (s.forward (w n) hx)
    rw [composeMaps,deriv_comp x (s.derivative n w (s.forward (w n) hx))
      (s.diff _ _ hx),norm_mul,pow_succ]
    exact (one_le_mul_of_one_le_of_one_le old step).trans_eq (by ring)

theorem derivative_upper (n : ℕ) (w : Path A) (hx : x ∈ Z) :
    ‖deriv (composeMaps g n w) x‖ ≤ s.ρ^n := by
  induction n generalizing x with
  | zero => simp [composeMaps]
  | succ n ih =>
    have step := (s.step (w n) x hx x hx).high
    rw [dslope_same] at step
    rw [composeMaps,deriv_comp x (s.derivative n w (s.forward (w n) hx))
      (s.diff _ _ hx),norm_mul,pow_succ]
    exact mul_le_mul (ih (s.forward _ hx)) step (norm_nonneg _)
      (pow_nonneg s.small.1.le _)

end CutOverlaps.Distortion.Data
