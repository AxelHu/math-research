import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

noncomputable section

namespace SharpChain

namespace Sample

open MeasureTheory

variable {α : Type*} {n : ℕ} {K : α → α → ℝ}

theorem prepend (hs : ∀ x y, K x y = K y x)
    (f : α → ℝ) (x : α) (u : Fin n → α) :
    let v : Fin (n+1) → α := Fin.cons x u
    (∑ i, ∑ j, K (v i) (v j)) + ∑ i, f (v i) =
      K x x + f x + ((∑ i, ∑ j, K (u i) (u j)) + ∑ i, (f (u i) + 2 * K x (u i))) := by
  simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_add_distrib,
    ← Finset.mul_sum]
  have he : (∑ i, K (u i) x) = ∑ i, K x (u i) := Finset.sum_congr rfl fun i _ => hs _ _
  rw [he]
  ring

variable [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

/-- A lower bound for every tuple, transferred to its average by integrating
one variable at a time. Only the one-variable integrals need to be constructed. -/
theorem lower_mean {d : ℝ} (hs : ∀ x y, K x y = K y x) (hd : ∀ x, K x x = d)
    (hi : ∀ x, Integrable (K x) μ) {g : α → ℝ} (hg : Integrable g μ)
    (he : ∀ x, (∫ y, K x y ∂μ) = g x)
    (N : ℕ) {f : α → ℝ} (hf : Integrable f μ) {c : ℝ}
    (hb : ∀ u : Fin N → α, c ≤ (∑ i, ∑ j, K (u i) (u j)) + ∑ i, f (u i)) :
    c ≤ N * d + (N : ℝ) * (N - 1) * (∫ x, g x ∂μ) + N * (∫ x, f x ∂μ) := by
  induction N generalizing f c with
  | zero =>
    simpa using hb Fin.elim0
  | succ N ih =>
    let a := (N : ℝ) * d + (N : ℝ) * (N - 1) * (∫ x, g x ∂μ) + N * (∫ x, f x ∂μ) + d
    have point : ∀ x, c ≤ a + (f x + (2 * N) * g x) := by
      intro x
      let F := fun y => f y + 2 * K x y
      have hF : Integrable F μ := hf.add ((hi x).const_mul 2)
      have h₀ (u : Fin N → α) :
          c - (d + f x) ≤ (∑ i, ∑ j, K (u i) (u j)) + ∑ i, F (u i) := by
        have h := hb (Fin.cons x u)
        rw [prepend hs f x u, hd] at h
        exact sub_le_iff_le_add'.mpr h
      have h₁ := ih hF h₀
      unfold F at h₁
      rw [integral_add hf ((hi x).const_mul 2), integral_const_mul, he] at h₁
      unfold a
      linarith only [h₁]
    have hsum : Integrable (fun x => f x + 2 * N * g x) μ := hf.add (hg.const_mul (2 * (N : ℝ)))
    have h' := integral_mono (μ := μ) (f := fun _ => c)
      (g := fun x => a + (f x + (2 * N) * g x))
      (integrable_const _) ((integrable_const a).add hsum) point
    rw [integral_add (integrable_const a) hsum,
      integral_add hf (hg.const_mul (2 * (N : ℝ))), integral_const_mul] at h'
    simp only [integral_const, probReal_univ, one_smul] at h'
    unfold a at h'
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [h']

end Sample

end SharpChain
