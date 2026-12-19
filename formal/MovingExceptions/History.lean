import MovingExceptions.Adaptive

/-! Weighted adaptive histories with a multiplicative loss at each move.
The history can remember any auxiliary witness through H. -/
namespace MovingExceptions
open Finset
variable {ι : Type*} [Fintype ι]

theorem history_bound (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i)
    (H : ∀ n : ℕ, (Fin n → ι) → ℝ → Prop)
    (start : ∀ u, H 0 u 1) {L : ℝ} (hL : 0 ≤ L)
    (d : ℕ)
    (step : ∀ n < d, ∀ u z, H n u z →
      ∃ f : ι → ℝ, (∀ i, H (n+1) (Fin.snoc u i) (f i)) ∧ ∑ i, w i * f i ≤ z * L) :
    ∃ F : (Fin d → ι) → ℝ, (∀ u, H d u (F u)) ∧
      ∑ u, (∏ j, w (u j)) * F u ≤ L^d := by
  induction d with
  | zero => exact ⟨fun _ => 1,start,by simp⟩
  | succ n ih =>
    obtain ⟨F,hF,hb⟩ := ih (fun j hj => step j (by omega))
    choose g hg hg' using fun u => step n (Nat.lt_succ_self n) u _ (hF u)
    let G (u : Fin (n+1) → ι) := g (Fin.init u) (u (Fin.last n))
    refine ⟨G,fun u => ?_,?_⟩
    · simpa [G] using hg (Fin.init u) (u (Fin.last n))
    rw [← Equiv.sum_comp (Fin.snocEquiv (fun _ : Fin (n+1) => ι)),Fintype.sum_prod_type,
      sum_comm]
    calc
      _ = ∑ u : Fin n → ι, (∏ j, w (u j)) * ∑ i, w i * g u i := by
        apply sum_congr rfl
        intro u _
        rw [mul_sum]
        apply sum_congr rfl
        intro i _
        change (∏ j, w ((Fin.snoc u i : Fin (n+1) → ι) j)) *
          G (Fin.snoc u i) = _
        rw [Fin.prod_univ_castSucc]
        simp [G,mul_assoc]
      _ ≤ ∑ u, (∏ j, w (u j)) * (F u * L) := by
        exact sum_le_sum fun u _ =>
          mul_le_mul_of_nonneg_left (hg' u) (prod_nonneg fun j _ => hw (u j))
      _ ≤ L^(n+1) := by
        simp only [← mul_assoc,← sum_mul,pow_succ]
        exact mul_le_mul_of_nonneg_right hb hL

end MovingExceptions
