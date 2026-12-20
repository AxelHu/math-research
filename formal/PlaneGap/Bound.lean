import PlaneGap.Groups
import PlaneGap.Posterior

/-! The posterior estimate in Lemma 3.1, including the conditional probability
calculation. Logarithms use Lean's value zero on the null cells. -/

noncomputable section

namespace PlaneGap

open Finset Real

namespace Law

variable {A B : Type*} [Fintype A] [DecidableEq B] (P : Law A)
  (E : A → Bool) (F : View A B)

def logPosterior (i : ℕ) (a : A) : ℝ :=
  log (P.hits E F i (F.obs i a) / P.cell F i (F.obs i a))

theorem log_inverse (i : ℕ) (a : A) :
    P.logPosterior E F i a = -logs (P.inverse E F) i a := by
  unfold logPosterior logs inverse ratio
  split
  · next h => simp [h]
  · rw [← log_inv, inv_div]

theorem squared_portion (w : ℕ → A → ℝ) (l r : ℕ) (a : A) :
    (portion (P.logPosterior E F) w l r a) ^ 2 =
      (portion (logs (P.inverse E F)) w l r a) ^ 2 := by
  have h : portion (P.logPosterior E F) w l r a =
      -portion (logs (P.inverse E F)) w l r a := by
    unfold portion
    rw [← sum_neg_distrib]
    apply sum_congr rfl
    intro i _
    rw [P.log_inverse, P.log_inverse]
    ring
  rw [h, neg_sq]

variable [Fintype B]

theorem posterior_bound {m : ℕ} (h : 0 < P.mass E)
    {w : ℕ → A → ℝ} (hw : Predictable F w) (G : Groups m) :
    ∑ i ∈ range m, (P.given E h).avg (fun a =>
      (portion (P.logPosterior E F) w (G.left i) (G.right i) a) ^ 2) ≤
        160 / √(P.mass E) := by
  simp_rw [P.squared_portion E F]
  have hs := (P.inverse_super E F h).selected_groups (P.inverse_ge E F) hw G
  unfold Super.potential at hs
  simp_rw [P.inverse_zero E F h] at hs
  rwa [avg_const, sqrt_div (by norm_num : (0:ℝ) ≤ 1), sqrt_one,
       ← mul_div_assoc, mul_one] at hs

end Law

end PlaneGap
