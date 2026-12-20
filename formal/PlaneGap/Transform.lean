import PlaneGap.Selection

/-! The selected and complementary transforms are compared on each interval. -/

noncomputable section

namespace PlaneGap

open Finset Real

variable {A B : Type*} [Fintype A] {P : Law A} {F : View A B} {x w : ℕ → A → ℝ}

def logs (x : ℕ → A → ℝ) (i : ℕ) (a : A) : ℝ := log (x i a)

namespace Super

theorem positive_portion (h : Super P F x) (hx : ∀ i a, 1 ≤ x i a)
    (hw : Predictable F w) {l r : ℕ} (hlr : l ≤ r) :
    P.avg (fun a => max (portion (logs x) w l r a) 0 ^ 2) ≤
      32 * (potential P x l - potential P x r) := by
  induction r, hlr using Nat.le_induction with
  | base =>
    simp only [portion, Ico_self, sum_empty, max_self, Law.avg_const]
    norm_num
  | succ r hlr ih =>
    have hs : Super P F (logs x) := h.logarithm hx
    let s := portion (logs x) w l r
    let t (a : A) := logs x (r+1) a - logs x r a
    let test (a : A) := 2 * max (s a) 0 * w r a
    have ht : F.reads r test := by
      intro a b hab
      have hv : s a = s b := portion_reads hs.visible hw l r hab
      unfold test
      rw [hv, hw.visible r hab]
    have hn (a : A) : 0 ≤ test a :=
      mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _)) (hw.nonneg r a)
    have hcross : P.avg (fun a => test a * t a) ≤ 0 :=
      hs.test (Nat.le_succ r) _ ht hn
    have hq : P.avg (fun a => t a ^ 2) ≤
        32 * (potential P x r - potential P x (r+1)) :=
      h.log_change hx (Nat.le_succ r)
    have step (a : A) :
        max (portion (logs x) w l (r+1) a) 0 ^ 2 ≤
          max (s a) 0 ^ 2 + test a * t a + t a ^ 2 := by
      rw [portion_succ _ _ hlr]
      exact cut_step (s a) (w r a) (t a) (hw.nonneg r a) (hw.le_one r a)
    have bound := P.avg_mono step
    rw [Law.avg_add, Law.avg_add] at bound
    change P.avg (fun a => max (s a) 0 ^ 2) ≤ _ at ih
    linarith

theorem selected_interval (h : Super P F x) (hx : ∀ i a, 1 ≤ x i a)
    (hw : Predictable F w) {l r : ℕ} (hlr : l ≤ r) :
    P.avg (fun a => (portion (logs x) w l r a) ^ 2) ≤
      160 * (potential P x l - potential P x r) := by
  have hsplit (a : A) := split_square (portion (logs x) w l r a)
    (portion (logs x) (fun i a => 1 - w i a) l r a)
  have hs := P.avg_mono hsplit
  simp_rw [portion_total _ _ hlr] at hs
  rw [Law.avg_add, Law.avg_add, Law.avg_mul, Law.avg_mul] at hs
  have hnet : P.avg (fun a => (logs x r a - logs x l a) ^ 2) ≤
      32 * (potential P x l - potential P x r) := h.log_change hx hlr
  linarith [h.positive_portion hx hw hlr,
            h.positive_portion hx hw.complement hlr]

end Super

end PlaneGap
