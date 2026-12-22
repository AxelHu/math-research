import CutOverlaps.PairHead

/-! Truncation of one packet costs two evaluations of the
uniform log-distortion estimate, regardless of any word length. -/

noncomputable section
open Set MobiusOverlaps.Cuts
namespace CutOverlaps.Line.Packets
open TestGeometry GroupGain Swap

variable {A : Type*} [Nonempty A] {f : A → ℝ → ℝ} {l b n : ℕ}
    (s : Interval f) (d : Distortion.Data f segment) (L : Bool → Word A l)
    {x y : ℝ}

def cost (d : Distortion.Data f segment) (b : ℕ) :=
  2 * (d.rate / Real.log 2) * d.ρ ^ b

theorem price (u : Word A n) (hx : x ∈ segment) (hy : y ∈ segment)
    (close : dist x y ≤ d.ρ ^ b) :
    |observation f u x - observation f u y| ≤ (d.rate / Real.log 2) * d.ρ ^ b := by
  rw [←Real.dist_eq]
  exact (distortion d u hx hy).trans (mul_le_mul_of_nonneg_left close
    (div_nonneg d.rate_nonneg (Real.log_pos (by norm_num : (1:ℝ) < 2)).le))

include s in
theorem single_error (a : Mark A b) (v : Word A b) (hx : x ∈ segment) (hy : y ∈ segment)
    (close : dist x y ≤ d.ρ ^ b) :
    |observation f (single L a v) x -
      (term f L b a.1 a.2 v + observation f a.1.2 y)| ≤ cost d b := by
  have p := price d (core L a v) (forward s a.1.2 hx) (forward s a.1.2 origin)
    (cylinder_bound d a.1.2 hx origin)
  have r := price d a.1.2 hx hy close
  rw [single_split s L a v hx,term,show (a.1,a.2) = a from rfl,add_sub_add_comm]
  exact ((abs_add_le _ _).trans (add_le_add p r)).trans_eq (by unfold cost; ring)

omit [Nonempty A] in
theorem sum_step {Z : (Word A b × Word A b) → Bool → Word A b → ℝ}
    (w : Groups A b (n+1)) :
    GroupGain.selected Z (n+1) w =
      Z (w.1 0).1 (w.1 0).2 (w.2 0) + GroupGain.selected Z n (GroupGain.tail w) := by
  rw [GroupGain.selected,Fin.sum_univ_succ]
  rfl

theorem join_error {a b x y u v C : ℝ} {n : ℕ}
    (front : |a - (x + u)| ≤ C) (back : |b - (y + v)| ≤ n*C) :
    |(a + b) - ((x + y) + (u + v))| ≤ ((n+1:ℕ):ℝ) * C := by
  rw [show a+b-((x+y)+(u+v)) = (a-(x+u)) + (b-(y+v)) by ring,Nat.cast_succ]
  exact ((abs_add_le _ _).trans (add_le_add front back)).trans_eq (by ring)

end CutOverlaps.Line.Packets
