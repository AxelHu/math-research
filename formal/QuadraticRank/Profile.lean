import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Twice the codimension costs for homogeneous and ordinary quadrics.
The shift is zero or one in these applications. The reduction below
also works with any nonnegative number of added variables. -/
namespace QuadraticRank

/-- Twice the number of quadratic coefficients in n + e variables. -/
def H (e n : ℤ) : ℤ := (n + e) * (n + e + 1)

/-- The maximum number of factors affordable on an integer budget.
Only budgets in the stated interval matter. -/
structure Profile where
  k : ℤ
  r : ℤ
  j : ℤ → ℤ
  hk : 1 ≤ k
  lower : ∀ c, 1 ≤ c → c ≤ k → c ≤ j c
  grow : ∀ c d, 1 ≤ c → c ≤ d → d ≤ k → j c + (d-c) ≤ j d
  gap : j k < r

namespace Profile

variable (P : Profile)

/-- Number of variables retained by the input projection at c. -/
def kept (c : ℤ) : ℤ := P.j c + (P.k-c)

/-- Number of variables discarded by the same projection. -/
def loss (c : ℤ) : ℤ := P.r - P.kept c

/-- Twice the cost of a rank constraint on the coefficient rows. -/
def output (e c : ℤ) : ℤ := c * (H e P.r - H e (P.j c) - 2*(P.k-c))

/-- Twice the cost of factoring through a common input projection. -/
def input (e c : ℤ) : ℤ :=
  P.k * (H e P.r - H e (P.kept c)) - 2*(P.k-c)*P.loss c

def budgets : Finset ℤ := Finset.Icc 1 P.k

@[simp]
theorem mem_budgets {c : ℤ} : c ∈ P.budgets ↔ 1 ≤ c ∧ c ≤ P.k := Finset.mem_Icc

@[simp]
theorem kept_last : P.kept P.k = P.j P.k := by simp [kept]

theorem kept_bounds {c : ℤ} (hc : c ∈ P.budgets) :
    P.k ≤ P.kept c ∧ P.kept c ≤ P.j P.k := by
  obtain ⟨h, h'⟩ := P.mem_budgets.mp hc
  unfold kept
  exact ⟨by linarith [P.lower c h h'], P.grow c P.k h h' le_rfl⟩

theorem positive_loss {c : ℤ} (hc : c ∈ P.budgets) : 1 ≤ P.loss c := by
  unfold loss
  have := (P.kept_bounds hc).2
  have := P.gap
  omega

def finalBlock : Finset ℤ := P.budgets.filter fun c => P.kept c = P.j P.k

theorem last_mem : P.k ∈ P.finalBlock :=
  Finset.mem_filter.mpr ⟨P.mem_budgets.mpr ⟨P.hk,le_rfl⟩, P.kept_last⟩

/-- The first budget with as many retained variables as at the last budget. -/
def first : ℤ := P.finalBlock.min' ⟨P.k, P.last_mem⟩

theorem first_spec : P.first ∈ P.budgets ∧ P.kept P.first = P.j P.k :=
  Finset.mem_filter.mp (Finset.min'_mem P.finalBlock ⟨P.k,P.last_mem⟩)

theorem first_le {c : ℤ} (hc : c ∈ P.budgets) (h : P.kept c = P.j P.k) :
    P.first ≤ c := Finset.min'_le _ c (Finset.mem_filter.mpr ⟨hc,h⟩)

theorem final_identity (e : ℤ) : P.input e P.k = P.output e P.k := by
  simp [input, output]

theorem final_difference (e : ℤ) {c : ℤ} (h : P.kept c = P.j P.k) :
    P.input e c - P.input e P.first = 2*(c-P.first)*(P.r-P.j P.k) := by
  unfold input loss
  rw [h,P.first_spec.2]
  ring

theorem final_dominance (e : ℤ) {c : ℤ} (hc : c ∈ P.budgets)
    (h : P.kept c = P.j P.k) (ne : c ≠ P.first) :
    P.input e P.first < P.input e c := by
  have hc' : 0 < c-P.first := sub_pos.mpr (lt_of_le_of_ne (P.first_le hc h) ne.symm)
  have hr : 0 < P.r-P.j P.k := sub_pos.mpr P.gap
  apply sub_pos.mp
  rw [P.final_difference e h]
  positivity

theorem first_vs_last (e : ℤ) : P.input e P.first ≤ P.output e P.k := by
  rw [← P.final_identity]
  by_cases he : P.k = P.first
  · rw [he]
  exact (P.final_dominance e (P.mem_budgets.mpr ⟨P.hk,le_rfl⟩) P.kept_last he).le

end Profile
end QuadraticRank
