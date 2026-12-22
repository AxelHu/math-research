import CutOverlaps.PairCurveChoice
import CutOverlaps.PairCurveHead

/-! Uniform recovery of the logarithmic derivative and the
choice of linear word lengths on a compact support. -/

noncomputable section
open Set Filter Topology Metric MobiusOverlaps.Cuts
namespace CutOverlaps.Curve
open TestGeometry GroupGain Components

variable {A 𝕜 : Type*} [Nonempty A] [RCLike 𝕜] {f : A → 𝕜 → 𝕜} {Z : Set 𝕜}
    {l b m n : ℕ} (d : Distortion.Data f Z) {x y : 𝕜}

variable (L : Bool → Word A l) (origin : (0:𝕜) ∈ Z)

open Phase
open Line.Packets (sum_step join_error)

include origin in
theorem recovery (b n : ℕ) (hx : x ∈ Z) :
    ∃ correction : (Fin n → Mark A b) → ℝ, ∀ w : Groups A b n,
      |observation f (spell L n w) x -
        (GroupGain.selected (term f L b) n w + correction w.1)| ≤ n * cost d b := by
  induction n with
  | zero =>
    refine ⟨fun _ => 0,?_⟩
    intro w
    have empty : product f (spell L 0 w) = id := rfl
    simp [observation,empty,GroupGain.selected,reading,Angles.radial]
  | succ n ih =>
    obtain ⟨offset,back⟩ := ih
    let correction (a : Fin (n+1) → Mark A b) : ℝ :=
      observation f (a 0).1.2 (pivot f x n (Fin.tail a)) + offset (Fin.tail a)
    refine ⟨correction,?_⟩
    intro w
    let r := GroupGain.tail w
    let a := w.1 0
    let v := w.2 0
    let t := spell L n r
    have expanded : observation f (spell L (n+1) w) x =
        observation f (single L a v) (product f t x) + observation f t x :=
      append d (single L a v) t hx
    have first := single_error d L origin a v (forward d t hx)
      (pivot_mem d r.1 hx) (pivot_close d L r hx)
    rw [expanded,sum_step]
    exact join_error first (back r)

omit [Nonempty A] in
theorem lengths (n C : ℕ) :
    ∃ D : ℕ, ∀ L : ℕ, 0 < L → ∃ b : ℕ, C*(L+1) ≤ b ∧ b ≤ D*L ∧
      radius d b ≤ period L ∧ (n:ℝ) * cost d b ≤ period L := by
  let K := (n:ℝ) * (2 * (d.rate / Real.log 2))
  have nn : 0 ≤ K := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg zero_le_two
    (div_nonneg d.rate_nonneg (Real.log_pos (by norm_num : (1:ℝ) < 2)).le))
  have cap : 0 < (K+1)*(diam Z + 1) :=
    mul_pos (add_pos_of_nonneg_of_pos nn zero_lt_one)
      (add_pos_of_nonneg_of_pos diam_nonneg zero_lt_one)
  obtain ⟨D,big,bound⟩ := Line.Packets.budget d.small cap C
  refine ⟨D*2,?_⟩
  intro L pos
  have le : D*(L+1) ≤ D*2*L := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have pw : 0 ≤ d.ρ ^ (D*(L+1)) := pow_nonneg d.small.1.le _
  have useful : (K+1) * radius d (D*(L+1)) ≤ period L := by
    refine le_trans ?_ (bound L)
    rw [radius,mul_assoc,mul_comm (d.ρ ^ _)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) pw)
      (add_nonneg nn zero_le_one)
  refine ⟨D*(L+1),Nat.mul_le_mul_right _ big,le,?_,?_⟩
  · exact (le_mul_of_one_le_left (radius_nn d _) (le_add_of_nonneg_left nn)).trans useful
  calc
    _ = K * radius d (D*(L+1)) := by unfold cost K; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (radius_nn d _)).trans useful

end CutOverlaps.Curve
