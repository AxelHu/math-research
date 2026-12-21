import CutOverlaps.SitePlans

/-! Use only a small positive fraction of the spelling length
for the angular experiment. The false-positive exponent can
be any smaller positive slope allowed by this fraction. -/

noncomputable section
open Filter Topology
namespace CutOverlaps.Guarded
open Components Angles Grid

variable {D d₀ δ γ : ℝ}

theorem listing_budget (e : Exponents D d₀) (C : ℝ) (k : ℕ) :
    ∀ᶠ L : ℕ in atTop, ∀ (n : ℕ) (γ : ℝ), γ*n ≤ e.margin*L →
      Budget e γ C k L n := by
  obtain ⟨_,_,ready⟩ := e.budgets 0
  filter_upwards [ready C k,polynomial_payment e.margin_pos C k] with L all pay
  intro n slope enough
  have data := all 0 (by simp)
  refine ⟨data.positive,data.large,data.count,?_⟩
  intro J cost
  have split : e.a*L = e.τ*L + e.margin*L + (e.margin*L + e.d*L) := by
    unfold Exponents.margin
    ring
  have prepaid : J * tolerance (e.τ*L + e.margin*L) ≤ 1 := by
    rw [tolerance_add,←mul_assoc]
    exact (mul_le_mul_of_nonneg_right cost (tolerance_pos _).le).trans pay
  rw [split,tolerance_add,←mul_assoc,←tolerance_add (slope*n)]
  exact (mul_le_of_le_one_left (tolerance_pos _).le prepaid).trans
    (tolerance_anti (add_le_add enough le_rfl))

theorem scale_width {T : ℕ} {t : ℝ} (m : ℕ) (pd : 0 < δ) (room : T*δ < t) :
    ∀ᶠ n : ℕ in atTop, m+T*Signal.linearLevel δ n ≤ Signal.linearLevel t n := by
  filter_upwards [Signal.line room (m+T)] with n low
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [Nat.cast_add,Nat.cast_mul]
  refine le_trans ?_ (Signal.lower _ _)
  linarith only [low,mul_le_mul_of_nonneg_left (Signal.upper pd.le n)
    (Nat.cast_nonneg T : (0:ℝ) ≤ T)]

theorem fee {a : ℝ} (nn : 0 ≤ a) (room : γ ≤ a*δ) (n : ℕ) :
    γ*n ≤ a*Signal.linearLevel δ n :=
  (mul_le_mul_of_nonneg_right room (Nat.cast_nonneg n : (0:ℝ) ≤ n)).trans
    ((mul_assoc _ _ _).le.trans (mul_le_mul_of_nonneg_left (Signal.lower δ n) nn))

end CutOverlaps.Guarded
