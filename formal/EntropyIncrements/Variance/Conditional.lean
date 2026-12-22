import EntropyIncrements.Variance.FiniteBounds

/-!
# The conditional-variance criterion in ordinary countable sums

Fixing a value of the signal in the first coordinate, average the
test over an independent remainder. The variance of this new function
is exactly the two-copy expression, including when several labels have
the same signal value.
-/

noncomputable section
open Finset Filter Real
open scoped Topology

namespace EntropyIncrements.Gauss.Factors

namespace Factor
universe u v
variable {G : Type v} (F : Factor.{u} G)
variable [AddCommGroup G]

def conditional (g : G → ℝ) (a : F.Label) :=
  F.law.mean fun b => g (F.X true (a true) + F.X false (b false))

theorem conditional_depends (g : G → ℝ) (a b : F.Label)
    (ha : F.X true (a true) = F.X true (b true)) :
    F.conditional g a = F.conditional g b := by
  simp only [conditional,ha]

variable {g : G → ℝ} {M : ℝ} (hg : ∀ x, |g x| ≤ M)
include hg

private theorem cond_point (a : F.Label) :
    Tendsto (fun n => F.cutCond n (g ∘ F.Y) a) atTop (𝓝 (F.conditional g a)) := by
  simp only [cutCond, Function.comp_apply, F.swap_output,conditional]
  exact F.law.limit_cut_fixed _ (F.law.bounded_mean (r := M) fun _ => hg _)

private theorem plain_envelope (a : F.Label) :
    (g ∘ F.Y) a ^ 2 ≤ F.law.cap (M^2) a := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (hg (F.Y a)) 2
  rw [sq_abs] at h
  unfold Law.cap
  exact h.trans (by linarith only [F.law.log_nonpos a])

private theorem cond_envelope (n : ℕ) (a : F.Label) :
    F.cutCond n (g ∘ F.Y) a ^ 2 ≤ F.law.cap (M^2) a := by
  have hb := F.cutCond_bound n (g ∘ F.Y) (M := M) (fun _ => hg _) a
  have h := pow_le_pow_left₀ (abs_nonneg _) hb 2
  rw [sq_abs] at h
  unfold Law.cap
  exact h.trans (by linarith only [F.law.log_nonpos a])

theorem conditional_mean :
    F.law.mean (F.conditional g) = F.law.mean (g ∘ F.Y) := by
  have ht := F.law.cut_first (F.cond_point hg) F.rectangles (sq_nonneg M)
    (fun n a _ => F.cond_envelope hg n a)
  have hc := F.law.limit_cut_fixed F.rectangles
    (F.law.bounded_mean (f := g ∘ F.Y) (r := M) fun _ => hg _)
  exact tendsto_nhds_unique ht (hc.congr' (Eventually.of_forall fun n => (F.cutCond_mean n _).symm))

theorem conditional_second :
    F.law.second (F.conditional g) = F.law.copies.mean (Law.cross F.swap (g ∘ F.Y)) := by
  have ht := F.law.cut_second (F.cond_point hg) F.rectangles (sq_nonneg M)
    (fun n a _ => F.cond_envelope hg n a)
  have hc := F.law.copies.limit_cut_fixed F.rectangles.copies
    (F.law.copies.bounded_sum (f := Law.cross F.swap (g ∘ F.Y))
      fun _ => F.law.cross_cap F.swap F.admissible (F.plain_envelope hg _) (F.plain_envelope hg _))
  exact tendsto_nhds_unique ht (hc.congr' (Eventually.of_forall fun n => (F.cutCond_second n _).symm))

omit hg in
theorem gain_eq (hb : Bounded g) : F.gain g = F.law.variance (F.conditional g) := by
  obtain ⟨M,hM⟩ := hb
  rw [Law.variance,F.conditional_mean hM,F.conditional_second hM]
  rfl

omit hg in
theorem gain_bounds (hb : Bounded g) : 0 ≤ F.gain g ∧ F.gain g ≤ F.spread g := by
  obtain ⟨M,hM⟩ := hb
  let f := g ∘ F.Y
  have he (n : ℕ) (a : F.Label) (_ha : a ∈ F.rectangles.cells n) := F.plain_envelope hM a
  have h (a : F.Label) : Tendsto (fun _ : ℕ => f a) atTop (𝓝 (f a)) :=
    tendsto_const_nhds
  have hu := F.law.cut_projected F.swap h F.rectangles (sq_nonneg M) he F.admissible F.swap_mem
  have hv := (F.law.cut_second h F.rectangles (sq_nonneg M) he).sub
    ((F.law.cut_first h F.rectangles (sq_nonneg M) he).pow 2)
  exact ⟨ge_of_tendsto' hu (fun n => F.finite_nonneg n f),
    le_of_tendsto_of_tendsto' hu hv (fun n => F.finite_le n f)⟩

end Factor

end EntropyIncrements.Gauss.Factors
