import CutOverlaps.HistoryJetDetect

/-! Propagate a small error measured on a short observation
interval to the whole inner cylinder. The normalization is linear. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Jet

variable {n : ℕ} {g f : ℝ → ℝ} {x M V v : ℝ}
variable {a b h w u t : ℝ}

theorem polynomial_value (n : ℕ) (short : |x-a| ≤ 1)
    (known : ∀ j ≤ n, |iteratedDeriv j f a| ≤ M) :
    |taylor f a n x| ≤ (n+1:ℝ)*M := by
  rw [taylor]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have term (j : Fin (n+1)) :
      |iteratedDeriv j f a / (j.val.factorial:ℝ) * (x-a)^j.val| ≤ M := by
    rw [abs_mul,abs_div,abs_pow,abs_of_nonneg (show (0:ℝ) ≤ (j.val.factorial:ℝ) from Nat.cast_nonneg _)]
    refine (mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (abs_nonneg _) short)).trans ?_
    refine (div_le_self (abs_nonneg _) ?_).trans (known j (Nat.le_of_lt_succ j.isLt))
    exact_mod_cast Nat.factorial_pos j.val
  refine (Finset.sum_le_sum (fun j _ => term j)).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]

theorem propagate {I : Set ℝ} (n : ℕ) (nn : 0 ≤ M) (p : 0 < h) (unit : h ≤ 1)
    (room : a + n*h ≤ b) (sub : Icc a b ⊆ I)
    (hf : AnalyticOnNhd ℝ f I) (bd : ∀ t ∈ I, Bound f t (n+1) M)
    (val : ∀ t ∈ Icc a b, |f t| ≤ M*h^(2^n))
    (inside : uIcc a x ⊆ I) (short : |x-a| ≤ w) (hw : w ≤ 1) :
    |f x| ≤ ((n+1:ℝ)*3^n*h + w^(n+1))*M := by
  have j := detect n nn p unit room (hf.mono sub) (fun t ht => bd t (sub ht)) val
  have poly := polynomial_value n (short.trans hw) j
  have rem := taylor_error n (hf.mono inside)
    (fun t ht => bd t (inside ht) _ (Nat.succ_pos _) le_rfl)
  have tri := abs_add_le (taylor f a n x) (f x - taylor f a n x)
  rw [add_sub_cancel] at tri
  refine tri.trans ((add_le_add poly (rem.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) short _) nn))).trans_eq ?_)
  ring

end CutOverlaps.History.Jet
