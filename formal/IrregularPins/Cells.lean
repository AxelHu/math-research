import IrregularPins.Clock

/-! The large class satisfies the required descendant bound before any class normalization. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles PairedEntropy Real
open scoped Classical

namespace IrregularPins


variable {Θ B : Type*} [Fintype Θ]
  (κ : Law Θ) (V : ℕ → Θ → B) (q ζ N : ℝ) (D : ℕ)

def profile (θ : Θ) (i : ℕ) := -log (κ.massAt (V i) θ)
def bucket (θ : Θ) := splitClass (profile κ V θ) q ζ N D

theorem class_card : Fintype.card (Option (Fin (D+1))) = D+2 := by
  simp

theorem light_code {θ : Θ} (hp : 0 < κ.w θ) (hl : bucket κ V q ζ N D θ = none) :
    exp (-(q*bits D+ζ*N)) ≤ κ.massAt (V D) θ := by
  have hh := low_class.mp hl
  unfold profile at hh
  apply (exp_le_exp.mpr (show -(q*bits D+ζ*N) ≤ log (κ.massAt (V D) θ) by linarith)).trans_eq
  exact exp_log (κ.massAt_pos _ hp)

def restrictedCell (j : Option (Fin (D+1))) (r i : ℕ) (θ : Θ) :=
  κ.mass (fun φ => V r φ = V r θ ∧ bucket κ V q ζ N D φ = j ∧ V i φ = V i θ) /
    κ.massAt (V r) θ

theorem descendant {θ : Θ} {r : Fin (D+1)} {i : ℕ} (hi : i ≤ D)
    (h : bucket κ V q ζ N D θ = some r) :
    restrictedCell κ V q ζ N D (some r) r i θ ≤ exp (-((q+ζ)*(bits i-bits r))) := by
  have h₁ : restrictedCell κ V q ζ N D (some r) r i θ ≤
      κ.massAt (V i) θ / κ.massAt (V r) θ :=
    div_le_div_of_nonneg_right (κ.mass_mono (fun _ he => he.2.2)) (κ.mass_nonneg _)
  apply h₁.trans
  rcases (show 0 ≤ κ.massAt (V r) θ from κ.mass_nonneg _).eq_or_lt with h₀|h₀
  · rw [← h₀,div_zero]
    exact (exp_pos _).le
  rcases (show 0 ≤ κ.massAt (V i) θ from κ.mass_nonneg _).eq_or_lt with h₂|h₂
  · rw [← h₂,zero_div]
    exact (exp_pos _).le
  have ht := (high_class (I:=profile κ V θ) h).2 i hi
  unfold profile at ht
  rw [← log_le_log_iff (div_pos h₂ h₀) (exp_pos _),log_div h₂.ne' h₀.ne',log_exp]
  linarith only [ht]

/-- The right-hand sides use the actual pin cell probabilities at the
given depth. The depth zero bound can include all fixed patch losses. -/
structure Regular (d e : ℝ) : Prop where
  half : bits D ≤ N/2
  small : 8*e ≤ ζ*N
  root : ∀ θ, 0 < κ.w θ → profile κ V θ 0 ≤ e
  increase : ∀ θ, 0 < κ.w θ → ∀ i ≤ D,
    profile κ V θ D-profile κ V θ i ≤ d*(bits D-bits i)+e

theorem enough_time {d e : ℝ} (hd : 0 < d) (hq : 0 ≤ q) (hz : 0 ≤ ζ)
    (R : Regular κ V ζ N D d e) {θ : Θ} {r : Fin (D+1)}
    (hp : 0 < κ.w θ) (h : bucket κ V q ζ N D θ = some r) :
    zoomFraction d ζ*N ≤ bits D-bits r :=
  zoom_time hd hq hz R.half R.small (R.root θ hp) (R.increase θ hp r (Nat.le_of_lt_succ r.isLt)) h

end IrregularPins
