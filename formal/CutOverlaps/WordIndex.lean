import CutOverlaps.WordDistortion
import CutOverlaps.DyadicRank

/-! A canonical scale for actual words, determined by one base
point. The annulus does not depend on the word length. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Distortion
open Components

variable {A 𝕜 : Type*} [RCLike 𝕜] [Nonempty A]
    {g : A → 𝕜 → 𝕜} {Z : Set 𝕜} {x y : 𝕜} {l : ℕ}

def rank (g : A → 𝕜 → 𝕜) (x : 𝕜) (G : Word A l) := index ‖Angles.slope g G x‖

namespace Data

variable (d : Data g Z)

include d in
theorem norm_range (G : Word A l) (hx : x ∈ Z) :
    0 < ‖Angles.slope g G x‖ ∧ ‖Angles.slope g G x‖ ≤ 1 := by
  have lower := d.derivative_lower l (extend G) hx
  have up := d.derivative_upper l (extend G) hx
  exact ⟨pos_of_mul_pos_right (zero_lt_one.trans_le lower)
      (pow_nonneg (zero_le_one.trans d.big) _),
    up.trans (pow_le_one₀ d.small.1.le d.small.2.le)⟩

theorem index_range {D : ℕ} (coeff : Real.log d.C ≤ D*Real.log 2)
    (G : Word A l) (hx : x ∈ Z) : rank g x G ≤ D*l :=
  index_bound (zero_lt_one.trans_le d.big) (d.norm_range G hx).1 (d.norm_range G hx).2
    (d.derivative_lower l (extend G) hx) coeff

theorem normalized (G : Word A l) (hx : x ∈ Z) (hy : y ∈ Z) :
    ‖Angles.scaled g (rank g x) G y‖ ≤ d.maximum ∧
      1 ≤ 2*d.maximum*‖Angles.scaled g (rank g x) G y‖ := by
  have two : ‖(2:𝕜)‖ = 2 := by norm_num
  have q := d.norm_range G hx
  obtain ⟨a,b⟩ := scaled_index q.1 q.2
  let v := rank g x G
  change (2:ℝ)^v * ‖Angles.slope g G x‖ ≤ 1 at a
  change 1 < 2*((2:ℝ)^v * ‖Angles.slope g G x‖) at b
  have h : Estimate (Angles.slope g G y) (Angles.slope g G x) d.maximum d.loss (dist y x) :=
    d.derivatives l (extend G) hx hy
  rw [Angles.scaled,norm_mul,norm_pow,two]
  have pos : 0 ≤ (2:ℝ)^v := by positivity
  have nn := zero_le_one.trans d.large
  constructor
  · exact (mul_le_mul_of_nonneg_left h.upper pos).trans
      (by linarith only [mul_le_mul_of_nonneg_left a nn])
  exact b.le.trans (by linarith only [mul_le_mul_of_nonneg_left h.lower pos])

end Data
end CutOverlaps.Distortion
