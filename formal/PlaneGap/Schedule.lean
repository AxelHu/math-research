import PlaneGap.Pieces

/-! A common finite average of nested observations and predictable selections. -/

noncomputable section

namespace PlaneGap

open Finset Real

structure Schedule (A B R : Type*) [Fintype R] where
  law : Law R
  view : R → View A B
  w : R → ℕ → A → ℝ
  predictable : ∀ r, Predictable (view r) (w r)

namespace Schedule

variable {A B C R : Type*} [Fintype A] [DecidableEq B] [Fintype R]
  (S : Schedule A B R) (P : Law A)

def score (l t : ℕ) (x : A) : ℝ :=
  S.law.avg (fun r => portion (P.info (S.view r)) (S.w r) l t x)

variable [DecidableEq C] (d : A → C) (h : ∀ c, 0 < P.mass (Law.event d c))

theorem score_change (h : ∀ c, 0 < P.mass (Law.event d c))
    (l t : ℕ) (x : A) (hx : 0 < P.p x) :
    S.score P l t x - S.score (P.given _ (h (d x))) l t x =
    S.law.avg (fun r => portion (P.logPosterior (Law.event d (d x)) (S.view r))
      (S.w r) l t x) := by
  rw [score, score, ← Law.avg_sub]
  congr 1
  funext r
  exact P.portion_change _ (S.view r) (h (d x)) x hx (by simp [Law.event]) (S.w r) l t

variable [Fintype C] [Fintype B]

theorem comparison {m : ℕ} (h : ∀ c, 0 < P.mass (Law.event d c))
    (hp : ∀ x, 0 < P.p x) (G : Groups m) :
    ∑ j ∈ range m, P.avg (fun x =>
      (S.score P (G.left j) (G.right j) x -
       S.score (P.given _ (h (d x))) (G.left j) (G.right j) x) ^ 2) ≤
    ∑ c, 160 * √(P.mass (Law.event d c)) := by
  let f (j : ℕ) (x : A) (r : R) :=
    portion (P.logPosterior (Law.event d (d x)) (S.view r))
      (S.w r) (G.left j) (G.right j) x
  calc
    _ ≤ ∑ j ∈ range m, P.avg (fun x => S.law.avg (fun r => f j x r ^ 2)) := by
      apply sum_le_sum
      intro j _
      apply P.avg_mono
      intro x
      dsimp only
      rw [S.score_change P d h _ _ x (hp x)]
      exact S.law.avg_sq (f j x)
    _ = S.law.avg (fun r => ∑ j ∈ range m, P.avg (fun x => f j x r ^ 2)) := by
      rw [Law.avg_sum]
      exact sum_congr rfl (fun j _ => P.avg_swap S.law (fun x r => f j x r ^ 2))
    _ ≤ _ := by
      have hb (r : R) := P.given_cost d (S.view r) h (S.predictable r) G
      have ht := S.law.avg_mono hb
      rw [Law.avg_const] at ht
      exact ht

end Schedule

end PlaneGap
