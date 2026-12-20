import PlaneGap.Coordinate

/-! Sum of variances when knowing the resampled coordinate removes its effect
after averaging the observations. -/

noncomputable section

namespace PlaneGap

open Finset Real

namespace Schedule

variable {I A B R : Type*} [DecidableEq I] [Fintype I] [Fintype A]
  [DecidableEq A] [DecidableEq B] [Fintype R]

theorem coordinate_positive (d : I → Law A) (hp : ∀ i a, 0 < (d i).p a)
    (i : I) (a : A) : 0 < (Law.joint d).mass (Law.event (coordinate i) a) := by
  rw [coordinate_mass]
  exact hp i a

def fixed (S : Schedule (I → A) B R) (d : I → Law A)
    (hp : ∀ i a, 0 < (d i).p a) (i : I) (l t : ℕ) (x : I → A) : ℝ :=
  S.score ((Law.joint d).given _ (coordinate_positive d hp i (x i))) l t x

theorem variance_selected [Fintype B] (S : Schedule (I → A) B R) (d : I → Law A)
    (hp : ∀ i a, 0 < (d i).p a) {m : ℕ} (G : Groups m)
    (hinv : ∀ i j, j < m → ∀ x y, S.fixed d hp i (G.left j) (G.right j) (mix {i} x y) =
      S.fixed d hp i (G.left j) (G.right j) x) :
    ∑ j ∈ range m,
      (Law.joint d).variance (S.score (Law.joint d) (G.left j) (G.right j)) ≤
    ∑ i, ∑ a, 160 * √((d i).p a) := by
  let f (i : I) (j : ℕ) := (Law.joint d).avg (fun x =>
    (S.score (Law.joint d) (G.left j) (G.right j) x -
     S.fixed d hp i (G.left j) (G.right j) x) ^ 2)
  have hpos (x : I → A) : 0 < (Law.joint d).p x :=
    prod_pos fun i _ => hp i (x i)
  calc
    _ ≤ ∑ j ∈ range m, ∑ i, f i j := by
      apply sum_le_sum
      intro j hj
      exact efron_stein d _ (fun i => S.fixed d hp i (G.left j) (G.right j))
        (fun i => hinv i j (mem_range.mp hj))
    _ ≤ _ := by
      rw [sum_comm]
      apply sum_le_sum
      intro i _
      have hc := S.comparison (Law.joint d) (coordinate i)
        (coordinate_positive d hp i) hpos G
      have ht : ∑ a, 160 * √((Law.joint d).mass (Law.event (coordinate i) a)) =
          ∑ a, 160 * √((d i).p a) := by simp only [coordinate_mass]
      exact hc.trans_eq ht

theorem variance_sum [Fintype B] (S : Schedule (I → A) B R) (d : I → Law A)
    (hp : ∀ i a, 0 < (d i).p a) {m : ℕ} (G : Groups m)
    (hinv : ∀ i l t x y, S.fixed d hp i l t (mix {i} x y) = S.fixed d hp i l t x) :
    ∑ j ∈ range m,
      (Law.joint d).variance (S.score (Law.joint d) (G.left j) (G.right j)) ≤
    ∑ i, ∑ a, 160 * √((d i).p a) := by
  exact S.variance_selected d hp G fun i _ _ => hinv i _ _

end Schedule

end PlaneGap
