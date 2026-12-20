import PlaneGap.FourthRoot

/-! The square potential for nonnegative supermartingales bounded below by one. -/

noncomputable section

namespace PlaneGap

open Real

variable {A B : Type*} [Fintype A] {P : Law A} {F : View A B} {x : ℕ → A → ℝ}

namespace Super

theorem logarithm (h : Super P F x) (hx : ∀ i a, 1 ≤ x i a) :
    Super P F (fun i a => log (x i a)) where
  visible i := fun hab => congrArg log (h.visible i hab)
  test := by
    intro i j hij w hw hp
    have hx' (k a) := zero_lt_one.trans_le (hx k a)
    have read : F.reads i (fun a => w a / x i a) := by
      intro a b hab
      dsimp only
      rw [hw hab, h.visible i hab]
    apply le_trans _ (h.test hij _ read (fun a => div_nonneg (hp a) (hx' i a).le))
    apply P.avg_mono
    intro a
    have hl := mul_le_mul_of_nonneg_left (log_tangent (hx' j a) (hx' i a)) (hp a)
    convert hl using 1
    ring

def potential (P : Law A) (x : ℕ → A → ℝ) (i : ℕ) : ℝ :=
  P.avg (fun a => √(x i a))

theorem potential_nonneg (P : Law A) (x : ℕ → A → ℝ) (i : ℕ) :
    0 ≤ potential P x i :=
  P.avg_nonneg (fun _ => sqrt_nonneg _)

theorem log_change (h : Super P F x) (hx : ∀ i a, 1 ≤ x i a)
    {i j : ℕ} (hij : i ≤ j) :
    P.avg (fun a => (log (x j a) - log (x i a)) ^ 2) ≤
      32 * (potential P x i - potential P x j) := by
  have read : F.reads i (fun a => (√(x i a))⁻¹) := by
    intro a b hab
    dsimp only
    rw [h.visible i hab]
  have hn := h.test hij _ read (fun a => inv_nonneg.mpr (sqrt_nonneg _))
  have hp := P.avg_mono (fun a => log_square (hx j a) (hx i a))
  have ht : P.avg (fun a => (x j a - x i a) / √(x i a)) ≤ 0 := by
    simpa only [div_eq_mul_inv, mul_comm] using hn
  rw [Law.avg_mul, Law.avg_sub, Law.avg_mul, Law.avg_sub] at hp
  unfold potential
  linarith

theorem potential_anti (h : Super P F x) (hx : ∀ i a, 1 ≤ x i a) :
    Antitone (potential P x) := by
  intro i j hij
  have h1 := h.log_change hx hij
  have h2 := P.avg_nonneg (fun a => sq_nonneg (log (x j a) - log (x i a)))
  linarith

end Super

end PlaneGap
