import PinnedProfiles.Price

/-! Transfer a displacement slab through reverse conditioning to a covariance estimate. -/

noncomputable section
open Finset SpreadProjections
open scoped Classical

namespace PinnedProfiles

variable {Ω Γ H K : Type*} [Fintype Ω] [Fintype Γ] [Fintype H] [Fintype K]
  {J b : ℕ} (R : Γ → ReverseTree Ω H K J b) (ν μ : Law Ω)

omit [Fintype Γ] [Fintype K] in
theorem slab_failure {i : ℕ} {x : Ω} {a u : ℝ} {bad : ℕ → Ω → Prop}
    (hac : ν.Dominated μ) (hx : 0 < ν.w x)
    (ht : tested R ν μ bad a u i x) (hu : 0 < u) (ha : a ≤ 2*u^2)
    (g : Γ) (d : Fin (b+1)) (outside : H → Prop)
    (hw : ∀ y, 0 < ν.w y → (R g).cut i d y = (R g).cut i d x →
      outside ((R g).level i y) → bad i y) :
    (μ.fibre ((R g).cut i d) ((R g).cut i d x)).mass
      (fun y => outside ((R g).level i y)) ≤ 2*u := by
  let f := (R g).cut i d
  let child := (R g).level i
  let A y := outside (child y)
  let P := μ.fibre f (f x)
  let Q := ν.fibre f (f x)
  obtain ⟨hk,hq⟩ := ht g d
  have h₁ : Q.mass A ≤ u := by
    rw [Law.conditional,Law.ev_indicator] at hq
    apply le_trans _ hq
    rw [← Law.ev_indicator,← Law.ev_indicator]
    apply Law.ev_mono
    intro y hy
    obtain ⟨he,hp⟩ := ν.in_fibre f hx hy
    by_cases hy' : A y
    · simp [mark,hy',hw y hp he hy']
    · rw [mark,if_neg hy']
      exact mark_nonneg _
  have h₂ : 2 * (Q.mass A - P.mass A)^2 ≤ 2*u^2 :=
    (ν.child_pinsker μ hac f child hx outside).trans (hk.trans ha)
  change P.mass A ≤ _
  by_contra! h
  have hh : 0 < P.mass A - Q.mass A - u := by linarith
  nlinarith [mul_pos hh (show 0 < P.mass A - Q.mass A + u by linarith)]

def variance (π : Law Ω) (Y : Ω → ℝ) := π.ev (fun x => (Y x - π.ev Y)^2)

theorem variance_center (π : Law Ω) (Y : Ω → ℝ) (c : ℝ) :
    variance π Y ≤ π.ev (fun x => (Y x-c)^2) := by
  have hs (t : ℝ) : π.ev (fun x => (Y x-t)^2) =
      π.ev (fun x => (Y x)^2) - 2*t*π.ev Y + t^2 := by
    rw [show (fun x => (Y x-t)^2) = (fun x => (Y x)^2 - 2*t*Y x + t^2) from
      funext fun x => by ring, Law.ev_add, Law.ev_sub, Law.ev_scale, Law.ev_const]
  rw [variance,hs,hs]
  linarith only [sq_nonneg (π.ev Y - c)]

/-- Full control of the exceptional child union suffices. No bound on a
conditional distribution inside a single child is requested. -/
theorem variance_slab (π : Law Ω) (Y : Ω → ℝ) (E : Ω → Prop) {c A B p : ℝ}
    (he : π.mass E ≤ p)
    (hin : ∀ x, 0 < π.w x → ¬E x → |Y x-c| ≤ A)
    (hout : ∀ x, 0 < π.w x → |Y x-c| ≤ B) :
    variance π Y ≤ A^2 + B^2*p := by
  apply (variance_center π Y c).trans
  have hs : π.ev (fun x => (Y x-c)^2) ≤
      π.ev (fun x => A^2 + B^2 * mark (E x)) := by
    apply π.ev_mono
    intro x hx
    by_cases hh : E x
    · rw [mark,if_pos hh,mul_one]
      have h := pow_le_pow_left₀ (abs_nonneg _) (hout x hx) 2
      rw [sq_abs] at h
      exact h.trans (le_add_of_nonneg_left (sq_nonneg A))
    · rw [mark,if_neg hh,mul_zero,add_zero]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hin x hx hh) 2
  rw [Law.ev_add,Law.ev_const,Law.ev_scale,Law.ev_indicator] at hs
  exact hs.trans (by gcongr)

end PinnedProfiles
