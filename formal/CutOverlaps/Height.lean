import CutOverlaps.WindowBounds

/-! Conversion from the logarithmic ratio of the two uniform
norms to the cutoff on the inner distance. One extra exponent
absorbs the upper bound on the outer norm. -/

noncomputable section
namespace CutOverlaps.Geometric
open Components Grid

def height (R d : ℝ) := 1 + Real.log (R/d) / Real.log 2

def permitted (a N : ℕ) (R d : ℝ) :=
  0 < d ∧ (a = 0 ∨ height R d ≤ magnitude ((a+3)*N))

variable {a N D : ℕ} {B C t d R : ℝ}

theorem height_bound (pos : 0 < R) (bound : R ≤ (2:ℝ)^B)
    (lower : tolerance t ≤ d) : height R d ≤ 1+B+t := by
  have nonzero := (tolerance_pos t).trans_le lower
  have up := Real.log_le_log pos bound
  have down := Real.log_le_log (tolerance_pos t) lower
  rw [Real.log_rpow (by norm_num : (0:ℝ) < 2)] at up
  rw [tolerance,Real.log_rpow (by norm_num : (0:ℝ) < 2)] at down
  rw [height,Real.log_div pos.ne' nonzero.ne',add_assoc,add_le_add_iff_left,
    div_le_iff₀ log_two_pos]
  linarith only [up,down]

theorem height_room (n : 1 ≤ N) (small : 1+B ≤ N) (size : t ≤ cap a N) :
    1+B+t ≤ magnitude ((a+3)*N) := by
  have large : (N:ℝ) ≤ cap a N := by
    unfold cap magnitude
    exact_mod_cast N.lt_two_pow_self.le.trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left N
        (by omega : 0 < a+2)))
  have high : 2 ≤ magnitude N := (by norm_num [magnitude] : 2 ≤ magnitude 1).trans
    (magnitude_mono n)
  rw [show a+3 = (a+2)+1 by omega,Nat.succ_mul,magnitude,pow_add]
  change 1+B+t ≤ cap a N*magnitude N
  have nn : 0 ≤ cap a N := (Nat.cast_nonneg _).trans large
  linarith only [size,small,large,mul_le_mul_of_nonneg_left high nn]

theorem permit (n : 1 ≤ N) (small : 1+B ≤ N) (pos : 0 < R) (bound : R ≤ (2:ℝ)^B)
    (size : within a N t) (lower : tolerance t ≤ d) : permitted a N R d := by
  refine ⟨(tolerance_pos _).trans_le lower,?_⟩
  rcases size with exactMode|size
  · exact Or.inl exactMode
  exact Or.inr ((height_bound pos bound lower).trans (height_room n small size))

theorem localized_height (n : 1 ≤ N) (nn : 0 ≤ t) (pos : 0 < R) (bound : R ≤ (2:ℝ)^B)
    (lower : tolerance t ≤ d) (base : 0 ≤ B) (loss : 0 ≤ C)
    (enough : 1+C*(1+B) ≤ D) :
    tolerance (((D*N:ℕ):ℝ)*(1+t)) ≤ d * tolerance (C*N*height R d) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right lower (tolerance_pos _).le)
  rw [←tolerance_add,Nat.cast_mul]
  apply tolerance_anti
  have one : (1:ℝ) ≤ N := by exact_mod_cast n
  have first : t ≤ (N:ℝ)*(1+t) :=
    le_trans (le_add_of_nonneg_left zero_le_one) (le_mul_of_one_le_left (by positivity) one)
  have second : height R d ≤ (1+B)*(1+t) :=
    (height_bound pos bound lower).trans (by nlinarith only [mul_nonneg base nn])
  have final := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right enough (Nat.cast_nonneg (α := ℝ) N))
    (by positivity : 0 ≤ 1+t)
  linarith only [first,mul_le_mul_of_nonneg_left second
    (by positivity : 0 ≤ C*N),final]

end CutOverlaps.Geometric
