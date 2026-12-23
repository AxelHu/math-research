import CutOverlaps.HistoryJetTaylor

/-! Reading a spatial jet from an arbitrarily short interval. Each
step takes just a first difference and halves the accuracy exponent. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Jet

variable {n : ℕ} {g f : ℝ → ℝ} {x M V v : ℝ}
variable {a b h : ℝ}

theorem first_difference (p : 0 < h)
    (hf : AnalyticOnNhd ℝ f (Icc x (x+h)))
    (bd : ∀ t ∈ Icc x (x+h), |iteratedDeriv 2 f t| ≤ M)
    (lo : |f x| ≤ M*h^2) (hi : |f (x+h)| ≤ M*h^2) :
    |deriv f x| ≤ 3*M*h := by
  have e : uIcc x (x+h) = Icc x (x+h) := uIcc_of_le (le_add_of_nonneg_right p.le)
  have tay := taylor_error (f := f) (a := x) (x := x+h) (M := M) 1
    (by rw [e]; exact hf) (by rw [e]; exact bd)
  rw [show taylor f x 1 (x+h) = f x + deriv f x * h by
    simp [taylor,Fin.sum_univ_two],add_sub_cancel_left,abs_of_pos p,show (1+1:ℕ) = 2 by decide] at tay
  apply le_of_mul_le_mul_right _ p
  rw [←abs_of_pos p,←abs_mul,abs_of_pos p]
  exact abs_le.mpr (by
    have a := abs_le.mp lo
    have b := abs_le.mp hi
    have c := abs_le.mp tay
    constructor <;> linarith)

theorem detect (n : ℕ) (nn : 0 ≤ M) (p : 0 < h) (unit : h ≤ 1)
    (room : a + n*h ≤ b) (hf : AnalyticOnNhd ℝ f (Icc a b))
    (bd : ∀ t ∈ Icc a b, Bound f t (n+1) M)
    (val : ∀ t ∈ Icc a b, |f t| ≤ M*h^(2^n)) :
    ∀ j ≤ n, |iteratedDeriv j f a| ≤ 3^n * M * h := by
  induction n generalizing b f M with
  | zero =>
    intro j hj
    obtain rfl : j = 0 := by omega
    simpa using val a ⟨le_rfl,by simpa using room⟩
  | succ n ih =>
    have le : h^(2^n) ≤ h := pow_le_of_le_one p.le unit (by positivity)
    have pos : 0 < h^(2^n) := by positivity
    have room' : a + n*h ≤ b-h := by push_cast at room; linarith
    have sub : Icc a (b-h) ⊆ Icc a b := Icc_subset_Icc le_rfl (sub_le_self _ p.le)
    have data (t) (ht : t ∈ Icc a (b-h)) :
        |deriv f t| ≤ (3*M) * h^(2^n) := by
      have part : Icc t (t+h^(2^n)) ⊆ Icc a b :=
        Icc_subset_Icc ht.1 (by linarith only [ht.2,le])
      refine first_difference pos (hf.mono part)
        (fun u hu => bd u (part hu) 2 (by decide) (by omega)) ?_ ?_
      · rw [←pow_mul,←pow_succ]
        exact val t (sub ht)
      rw [←pow_mul,←pow_succ]
      exact val _ (part ⟨le_add_of_nonneg_right pos.le,le_rfl⟩)
    intro j hj
    cases j with
    | zero =>
      have ab : a ≤ b := by
        have : 0 ≤ (n:ℝ)*h := by positivity
        linarith
      rw [iteratedDeriv_zero]
      refine (val a ⟨le_rfl,ab⟩).trans (mul_le_mul ?_
        (pow_le_of_le_one p.le unit (by positivity)) (by positivity) (by positivity))
      exact le_mul_of_one_le_left nn (one_le_pow₀ (by norm_num))
    | succ j =>
      have diff : AnalyticOnNhd ℝ (deriv f) (Icc a (b-h)) :=
        fun _ h => (hf _ (sub h)).deriv
      have up (t) (ht : t ∈ Icc a (b-h)) : Bound (deriv f) t (n+1) (3*M) := by
        intro k _ hk
        rw [←iteratedDeriv_succ']
        exact (bd t (sub ht) (k+1) (Nat.succ_pos _) (Nat.succ_le_succ hk)).trans (by linarith)
      rw [iteratedDeriv_succ']
      refine (ih (by positivity) room' diff up data j (Nat.le_of_succ_le_succ hj)).trans_eq ?_
      ring

end CutOverlaps.History.Jet
