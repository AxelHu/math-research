import AnalyticOverlaps.FieldBuffer

/-!
# Uniform control of a finite power

The base map in a finite trace can have many intermediate moves.
Their full error is paid within each step. Only the actual endpoint
displacement accumulates from one step to the next.
-/

noncomputable section
namespace AnalyticOverlaps.Field
open Set Metric Filter Topology Function

variable {ι : Type*} {φ : ι → ℂ → ℂ} {Ω K L : Set ℂ}
variable {δ ε η r M s t : ℝ} {f A B : ℂ → ℂ} {n : ℕ}

structure Repeated (Ω : Set ℂ) (φ : ι → ℂ → ℂ) (K : Set ℂ) (f A : ℂ → ℂ)
    (s M ε η : ℝ) (n : ℕ) : Prop where
  analytic : AnalyticOnNhd ℂ (A^[n]) K
  trace : Trace Ω φ K ε (A^[n])
  distance : ∀ x ∈ K, ‖A^[n] x - x‖ ≤ (n * s) * M
  error : ∀ x ∈ K, ‖A^[n] x - x - ((n * s : ℝ) : ℂ) * f x‖ ≤ 2 * η * (n * s)

lemma step_le (hs : 0 < s) (hm : 0 < M) (n : ℕ) :
    (n * s) * M ≤ ((n.succ : ℝ) * s) * M :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n)
    hs.le) hm.le

theorem Side.repeated (h : Side Ω φ L δ s f A) (hs : 0 < s)
    (hb : Buffer Ω K L f r M η) (he : 0 < ε)
    (hδ : δ ≤ ε / 2) (h₁ : δ ≤ 1) (hη : δ ≤ η)
    (hn : (n * s) * M ≤ min r (ε / 2)) :
    Repeated Ω φ K f A s M ε η n := by
  induction n with
  | zero =>
    have hk := hb.inner.trans hb.outer
    exact ⟨analyticOnNhd_id, Trace.empty hk he.le, by simp, by simp⟩
  | succ n ih =>
    have ht := (step_le hs hb.positive n).trans hn
    have prev := ih ht
    have hu : (n * s) * M ≤ r := ht.trans (min_le_left _ _)
    have hv : (n * s) * M ≤ ε / 2 := ht.trans (min_le_right _ _)
    have hm : MapsTo (A^[n]) K L := fun x hx =>
      (hb.near x hx _ ((prev.distance _ hx).trans hu)).1
    constructor
    · rw [iterate_succ']
      exact h.analytic.comp prev.analytic hm
    · rw [iterate_succ']
      exact prev.trace.append h.trace hb.inner hm prev.distance (by linarith) (by linarith)
    · intro x hx
      rw [iterate_succ_apply', ← dist_eq_norm]
      apply (dist_triangle _ (A^[n] x) x).trans
      rw [dist_eq_norm, dist_eq_norm]
      exact (add_le_add (h.displacement hs h₁ hb (hm hx)) (prev.distance x hx)).trans
        (le_of_eq (by push_cast; ring))
    · intro x hx
      rw [iterate_succ_apply']
      have h₀ := h.frozen hs hη hb hx ((prev.distance x hx).trans hu)
      have hid : A (A^[n] x) - x - (((n + 1 : ℕ) * s : ℝ) : ℂ) * f x =
          (A (A^[n] x) - A^[n] x - (s : ℂ) * f x) +
          (A^[n] x - x - ((n * s : ℝ) : ℂ) * f x) := by
        push_cast
        ring
      rw [hid]
      exact (norm_add_le _ _).trans ((add_le_add h₀ (prev.error _ hx)).trans
        (le_of_eq (by push_cast; ring)))

lemma Side.inverse_iterate (h : Side Ω φ L δ s f A) (hs : 0 < s)
    (hb : Buffer Ω K L f r M η) (he : 0 < ε)
    (hδ : δ ≤ ε / 2) (h₁ : δ ≤ 1) (hη : δ ≤ η)
    (hinv : LeftInvOn B A L) (hn : (n * s) * M ≤ min r (ε / 2)) :
    LeftInvOn (B^[n]) (A^[n]) K := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    have ht := (step_le hs hb.positive n).trans hn
    have hp := h.repeated hs hb he hδ h₁ hη ht
    intro x hx
    have hm := (hb.near x hx _ ((hp.distance x hx).trans (ht.trans (min_le_left _ _)))).1
    rw [iterate_succ_apply' A, iterate_succ_apply B, hinv hm]
    exact ih ht hx

end AnalyticOverlaps.Field
