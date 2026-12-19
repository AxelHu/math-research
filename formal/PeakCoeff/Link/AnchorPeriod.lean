import PeakCoeff.Link.NearPeak

/-! A zero-offset anchor yields the same return word for all peaks.
The order of its state permutation suffices, even without computing
the order of any rotation in the ambient space. -/
noncomputable section
namespace PeakLink
open PeakFlat.RenewalWordSummability PeakFlat.RenewalGaugeCocycle

variable {I J : Type*} (d : I → ℕ) (R : I → Equiv.Perm J) (i₀ : I)

theorem repeat_duration (n : ℕ) :
    wordDuration d (List.replicate n i₀) = n*d i₀ := by
  induction n with
  | zero => simp [wordDuration]
  | succ n ih =>
    rw [List.replicate_succ,wordDuration,ih,Nat.succ_mul,add_comm]

theorem repeat_action (n : ℕ) (k : J) :
    wordState R (List.replicate n i₀) k=(R i₀^n) k := by
  induction n generalizing k with
  | zero => rw [pow_zero]; rfl
  | succ n ih =>
    rw [List.replicate_succ,wordState,ih,pow_succ]
    rfl

theorem repeat_phase (A : ℤ → J → I → ℂ) (h : ∀ n k, A n k i₀=1)
    (m : ℕ) (n : ℤ) (k : J) : wordPhase d R A (List.replicate m i₀) n k=1 := by
  induction m generalizing n k with
  | zero => rfl
  | succ m ih => rw [List.replicate_succ,wordPhase,h,ih,one_mul]

def anchorWord [Fintype J] : List I := List.replicate (orderOf (R i₀)) i₀

def period [Fintype J] : ℕ := wordDuration d (anchorWord R i₀)

theorem period_pos [Fintype J] (hd : 0 < d i₀) : 0 < period d R i₀ := by
  rw [period,anchorWord,repeat_duration]
  exact Nat.mul_pos (orderOf_pos _) hd

theorem anchor_return [Fintype J] (k : J) : wordState R (anchorWord R i₀) k=k := by
  rw [anchorWord,repeat_action,pow_orderOf_eq_one]
  rfl

theorem period_gauge [Fintype J] (u : ℤ → J → ℂ) (A : ℤ → J → I → ℂ)
    (h : ∀ n k, A n k i₀=1)
    (hg : ∀ n k i, u n k=A n k i*u (n-d i) (R i k)) :
    ∀ k, Function.Periodic (u · k) (period d R i₀ : ℤ) :=
  gauge_period_from_neutral_word d R A u hg (anchorWord R i₀)
    (anchor_return R i₀) (repeat_phase d R i₀ A h _)

end PeakLink
