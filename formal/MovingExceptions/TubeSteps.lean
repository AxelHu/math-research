import MovingExceptions.TubeTriangular
import MovingExceptions.TubeGrid

/-! Round the current row on the current point. Rounding at the input
point instead can magnify all the previous errors. -/
noncomputable section
namespace MovingExceptions.Strips

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n m : ℕ}
  {B p s r L : ℝ}

theorem near {f : E →L[ℝ] ℝ} {x y : E} {c t : ℝ}
    (hf : ‖f‖ ≤ B) (hx : |f x - c| ≤ r) (hy : dist x y ≤ t) :
    |f y - c| ≤ B * t + r := by
  apply (abs_sub_le _ (f x) _).trans
  apply add_le_add _ hx
  rw [← map_sub, ← Real.norm_eq_abs]
  apply (f.le_opNorm _).trans
  rw [dist_comm,dist_eq_norm_sub] at hy
  exact mul_le_mul hf hy (norm_nonneg _) ((norm_nonneg _).trans hf)

def levels (c : Fin n → ℝ) (L z : ℝ) (a : Fin n → Fin m) (i : Fin n) :=
  c i + bin L z (a i)

/-- A point in all the strips can be moved onto one of the exact
level sets at cost at most s per row. Neither a Euclidean norm on
the parameter space nor compactness of its unit ball is needed. -/
theorem round_rows (R : Fin n → E →L[ℝ] ℝ) (c : Fin n → ℝ) (x : E)
    (h : Separated R p) (hp : 0 < p) (hs : 0 < s) (hb : 0 ≤ B)
    (hf : ∀ i, ‖R i‖ ≤ B) (hx : ∀ i, |R i x - c i| ≤ r)
    (hw : B * (n * s) + r ≤ L) (hl : L < (m:ℝ) * (p*s)) :
    ∃ (a : Fin n → Fin m) (y : E), Rows R y = levels c L (p*s) a ∧ dist x y ≤ n*s := by
  induction n with
  | zero => exact ⟨Fin.elim0,x,funext (fun i => Fin.elim0 i),by simp⟩
  | succ n ih =>
    have hw' : B * ((n:ℝ) * s) + r ≤ L := by
      rw [Nat.cast_succ,add_mul,one_mul,mul_add] at hw
      linarith [mul_nonneg hb hs.le]
    obtain ⟨a,y,hy,hd⟩ := ih (fun i => R i.castSucc) (fun i => c i.castSucc) h.init
      (fun i => hf i.castSucc) (fun i => hx i.castSucc) hw'
    let j := Fin.last n
    obtain ⟨k,hk⟩ := quantize (mul_pos hp hs) hl ((near (hf j) (hx j) hd).trans hw')
    obtain ⟨z,hz,hj,hd'⟩ := correct h hp y (c j + bin L (p*s) k)
    refine ⟨Fin.snoc a k,z,funext ?_,?_⟩
    · intro i
      induction i using Fin.lastCases with
      | last => simpa [levels,j] using hj
      | cast i =>
        rw [rows_apply,hz]
        simpa [levels] using congrFun hy i
    · have hdyz : dist y z ≤ s := by
        apply hd'.trans
        apply (div_le_iff₀ hp).mpr
        rw [mul_comm s p]
        convert hk using 2
        unfold j
        ring
      rw [Nat.cast_succ,add_mul,one_mul]
      exact (dist_triangle x y z).trans (add_le_add hd hdyz)

end MovingExceptions.Strips
