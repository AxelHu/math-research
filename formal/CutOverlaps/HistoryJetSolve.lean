import CutOverlaps.HistoryJetBound

/-! The two maps being compared may have exponentially small
derivatives. A common output scale cancels at every order. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Jet

variable {n : ℕ} {g f : ℝ → ℝ} {x M V v : ℝ}

theorem solve (hM : 1 ≤ M) (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (f g : ℝ → ℝ) (x V : ℝ), 0 < V →
      AnalyticAt ℝ g (f x) → AnalyticAt ℝ f x → V ≤ M * |deriv g (f x)| →
      Bound g (f x) n (M*V) → Bound (g ∘ f) x n (M*V) → Bound f x n C := by
  induction n with
  | zero => exact ⟨1,le_rfl,fun _ _ _ _ _ _ _ _ _ _ _ a b => by omega⟩
  | succ n ih =>
    obtain ⟨C,hC,ctrl⟩ := ih
    let D := M * (factor (n+1) C * M + M)
    refine ⟨max C D,hC.trans (le_max_left _ _),?_⟩
    intro f g x V hV hg hf low G F
    have e := ctrl f g x V hV hg hf low (G.mono (Nat.le_succ _) le_rfl)
      (F.mono (Nat.le_succ _) le_rfl)
    refine (e.mono le_rfl (le_max_left _ _)).next (le_trans ?_ (le_max_right _ _))
    have m := zero_le_one.trans hM
    have b := chain hg hf (Nat.succ_pos n) hC (show (1:ℝ) ∈ Icc 0 1 from
      ⟨zero_le_one,le_rfl⟩) (mul_nonneg m hV.le)
      (fun j hj h => G j (zero_lt_one.trans hj) h)
      (fun j hj h => by rw [mul_one]; exact e j hj (Nat.le_of_lt_succ h))
    rw [one_pow,mul_one,abs_sub_comm] at b
    have main := (abs_sub_le _ (iteratedDeriv (n+1) (g ∘ f) x) 0).trans
      (add_le_add b (show |iteratedDeriv (n+1) (g ∘ f) x - 0| ≤ M*V by
        rw [sub_zero]; exact F _ (Nat.succ_pos _) le_rfl))
    rw [sub_zero,abs_mul] at main
    apply le_of_mul_le_mul_left _ hV
    calc
      _ ≤ M * |deriv g (f x)| * |iteratedDeriv (n+1) f x| :=
        mul_le_mul_of_nonneg_right low (abs_nonneg _)
      _ ≤ M * (factor (n+1) C * (M*V) + M*V) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left main m
      _ = V * D := by unfold D; ring

end CutOverlaps.History.Jet
