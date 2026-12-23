import CutOverlaps.HistoryJetStep

/-! Higher derivatives of every actual product after dividing by
its own slope. The geometric sum is over the successive suffixes. -/

noncomputable section
open Set Filter Topology
open scoped Classical
namespace CutOverlaps.History.Jet

variable {n : ℕ} {g f : ℝ → ℝ} {x M V v : ℝ}
open MobiusOverlaps.Cuts Components Distortion

variable {A : Type*} {F : A → ℝ → ℝ} {I : Set ℝ} (d : Data F I)
    (an : ∀ i, AnalyticOnNhd ℝ (F i) I)

include d an

theorem ratio [Finite A] (k : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ n (w : Path A) x, x ∈ I →
      Bound (composeMaps F n w) x k (M*|deriv (composeMaps F n w) x|) := by
  induction k with
  | zero => exact ⟨1,le_rfl,fun _ _ _ _ _ a b => by omega⟩
  | succ k ih =>
    obtain ⟨M,hm,old⟩ := ih
    obtain ⟨V,hv,single⟩ := finite d.compact an (k+1)
    let L := factor (k+1) M * V * d.C
    have v := mul_nonneg (factor_nn (k+1) hm) (zero_le_one.trans hv)
    have l : 0 ≤ L := mul_nonneg v (zero_le_one.trans d.big)
    have now (n : ℕ) (w : Path A) (x : ℝ) (hx : x ∈ I) :
        |iteratedDeriv (k+1) (composeMaps F n w) x| ≤
          total d L n * |deriv (composeMaps F n w) x| := by
      induction n generalizing w with
      | zero =>
        simp only [total,Finset.range_zero,Finset.sum_empty,mul_zero,add_zero,composeMaps,
          deriv_id,abs_one,mul_one,iteratedDeriv_id,if_neg (Nat.succ_ne_zero _)]
        split <;> norm_num
      | succ n ih =>
        let y := shift 1 w
        let t := composeMaps F n y
        have a := words d an n y x hx
        have seen := compose_invariant d.forward n y hx
        have high : |deriv t x| ≤ d.ρ^n := by
          rw [←Real.norm_eq_abs]; exact d.derivative_upper n y hx
        have unit : |deriv t x| ∈ Icc (0:ℝ) 1 :=
          ⟨abs_nonneg _,high.trans (pow_le_one₀ d.small.1.le d.small.2.le)⟩
        have b := an (w 0) _ seen
        have e := chain b a (Nat.succ_pos k) hm unit (zero_le_one.trans hv)
          (fun j hj h => single _ _ seen j (zero_lt_one.trans hj) h)
          (fun j hj h => old n y x hx j hj (Nat.le_of_lt_succ h))
        have low := (d.step (w 0) _ seen _ seen).minimum
        rw [Real.norm_eq_abs] at low
        rw [compose_first,total_next,deriv_comp x b.differentiableAt a.differentiableAt]
        exact step e (ih y) high low v
    let C := 1 + L * (1-d.ρ)⁻¹
    refine ⟨max M C,hm.trans (le_max_left _ _),?_⟩
    intro n w x hx
    refine ((old n w x hx).mono le_rfl
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))).next ?_
    exact (now n w x hx).trans (mul_le_mul_of_nonneg_right
      ((total_le d L l n).trans (le_max_right _ _)) (abs_nonneg _))

theorem normalized_words [Finite A] (k : ℕ) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ n (w : Path A) x, x ∈ I → ∀ y ∈ I,
      Bound (composeMaps F n w) x k (M*|deriv (composeMaps F n w) y|) := by
  obtain ⟨M,hm,b⟩ := ratio d an k
  refine ⟨M*d.maximum,one_le_mul_of_one_le_of_one_le hm d.large,?_⟩
  intro n w x hx y hy
  refine (b n w x hx).mono le_rfl ?_
  rw [mul_assoc,←Real.norm_eq_abs,←Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (d.derivatives n w hy hx).upper (zero_le_one.trans hm)

end CutOverlaps.History.Jet
