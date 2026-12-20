import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! Finite products of shift-minus-frequency operators. -/

noncomputable section
namespace AtomicProfiles
open Filter Function Finset
open scoped Topology

def eliminate : {m : ℕ} → (Fin m → ℂ) → (ℕ → ℂ) → ℕ → ℂ
  | 0, _, f, t => f t
  | m+1, w, f, t =>
      eliminate (fun i : Fin m => w i.succ) f (t+1) -
        w 0 * eliminate (fun i : Fin m => w i.succ) f t

lemma eliminate_sum {m : ℕ} (w : Fin m → ℂ) (S : Finset ℂ) (z : ℂ → ℂ) (t : ℕ) :
    eliminate w (fun n => ∑ c ∈ S, c^n * z c) t =
      ∑ c ∈ S, c^t * z c * ∏ i, (c - w i) := by
  induction m generalizing t with
  | zero => simp [eliminate]
  | succ m ih =>
    rw [eliminate, ih, ih, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro c _
    rw [Fin.prod_univ_succ, pow_succ]
    ring

lemma eliminate_zero {m : ℕ} (w : Fin m → ℂ) (S : Finset ℂ) (z : ℂ → ℂ)
    (h : ∀ c ∈ S, ∃ i, w i = c) (t : ℕ) :
    eliminate w (fun n => ∑ c ∈ S, c^n * z c) t = 0 := by
  rw [eliminate_sum]
  apply sum_eq_zero
  intro c hc
  obtain ⟨i,hi⟩ := h c hc
  rw [prod_eq_zero (mem_univ i) (sub_eq_zero.mpr hi.symm), mul_zero]

lemma eliminate_tendsto {m : ℕ} {w : ℕ → Fin m → ℂ} {v : Fin m → ℂ}
    {f : ℕ → ℕ → ℂ} {g : ℕ → ℂ}
    (hw : ∀ i, Tendsto (fun j => w j i) atTop (𝓝 (v i)))
    (hf : ∀ t, Tendsto (fun j => f j t) atTop (𝓝 (g t))) (t : ℕ) :
    Tendsto (fun j => eliminate (w j) (f j) t) atTop (𝓝 (eliminate v g t)) := by
  induction m generalizing t with
  | zero => simpa only [eliminate] using hf t
  | succ m ih =>
    have ht (n) := ih (w := fun j i => w j i.succ) (v := fun i => v i.succ)
      (fun i => hw i.succ) n
    simpa only [eliminate] using (ht (t+1)).sub ((hw 0).mul (ht t))

end AtomicProfiles
