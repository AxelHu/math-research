import TerminalDensity.LocalAdd.Limit
import Mathlib.MeasureTheory.Function.Floor

/-! The three thresholded step functions associated with a finite reflection array. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace TerminalDensity.LocalAdd

def arrayIn (N i : ℕ) (ε : ℝ) (α : ℕ → ℝ) (x : ℝ) : ℝ :=
  if (i : ℝ) + ε < α ⌊(N : ℝ)*x⌋₊ then 1 else 0

def arrayOut (N p i : ℕ) (R : ℕ → ℕ) (x : ℝ) : ℝ :=
  if i + R ⌊(N : ℝ)*x⌋₊ < p then 1 else 0

def arrayActive (N : ℕ) (E : ℕ → ℝ) (x : ℝ) : ℝ :=
  E ⌊(N : ℝ)*x⌋₊

def arrayError (N p : ℕ) (α : ℕ → ℝ) (R : ℕ → ℕ) (E : ℕ → ℝ) : ℝ :=
  ∑ u ∈ Finset.range N, E u *
    ∑ k ∈ Finset.Ico 1 u, max (α k + (R (2*u-k) : ℝ) - (p : ℝ)) 0

def arrayTV (N : ℕ) (α : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, |α (k+1) - α k|

theorem arrayActive_profile (N : ℕ) {E : ℕ → ℝ} (hE : ∀ u, E u ∈ Icc (0 : ℝ) 1) :
    Profile (arrayActive N E) where
  meas := (measurable_of_countable E).comp (measurable_const.mul measurable_id).nat_floor
  nn _ := (hE _).1
  top _ := (hE _).2

theorem arrayIn_profile (N i : ℕ) (ε : ℝ) (α : ℕ → ℝ) : Profile (arrayIn N i ε α) := by
  apply arrayActive_profile N (E := fun l => if (i : ℝ) + ε < α l then 1 else 0)
  intro l
  split <;> simp

theorem arrayOut_profile (N p i : ℕ) (R : ℕ → ℕ) : Profile (arrayOut N p i R) := by
  apply arrayActive_profile N (E := fun j => if i + R j < p then 1 else 0)
  intro j
  split <;> simp

namespace ArrayTransfer

/-- The reflected cell may move one place either way, even at a grid endpoint. -/
theorem floor_pair {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ⌊a⌋₊ ≤ ⌊b⌋₊ ∧ ⌊a⌋₊ + ⌊2*b-a⌋₊ ≤ 2*⌊b⌋₊ + 1 ∧
      2*⌊b⌋₊ ≤ ⌊a⌋₊ + ⌊2*b-a⌋₊ + 1 := by
  have hb := ha.trans hab
  have hc : 0 ≤ 2*b-a := by linarith
  have h₁ : (⌊a⌋₊ : ℝ) + (⌊2*b-a⌋₊ : ℝ) < 2*(⌊b⌋₊ : ℝ) + 2 := by
    linarith only [Nat.floor_le ha, Nat.floor_le hc, Nat.lt_floor_add_one b]
  have h₂ : 2*(⌊b⌋₊ : ℝ) < (⌊a⌋₊ : ℝ) + (⌊2*b-a⌋₊ : ℝ) + 2 := by
    linarith only [Nat.floor_le hb, Nat.lt_floor_add_one a, Nat.lt_floor_add_one (2*b-a)]
  have h₃ : ⌊a⌋₊ + ⌊2*b-a⌋₊ < 2*⌊b⌋₊ + 2 := by exact_mod_cast h₁
  have h₄ : 2*⌊b⌋₊ < ⌊a⌋₊ + ⌊2*b-a⌋₊ + 2 := by exact_mod_cast h₂
  exact ⟨Nat.floor_mono hab, by omega, by omega⟩

def edges (u : ℕ) : Finset ℕ := {0, 1, u-1, u}

theorem edges_card (u : ℕ) : (edges u).card ≤ 4 := by
  unfold edges
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  simpa using Finset.card_insert_le (u-1) ({u} : Finset ℕ)

/-- Away from four possible boundary cells there is a legal row test. -/
theorem legal_test {l j u : ℕ} (hlu : l ≤ u) (h₁ : l+j ≤ 2*u+1)
    (h₂ : 2*u ≤ l+j+1) (hgood : l ∉ edges u) :
    ∃ k ∈ Finset.Ico 1 u, 2*u-k = j ∧ (k = l ∨ k = l+1 ∨ k+1 = l) := by
  simp only [edges, Finset.mem_insert, Finset.mem_singleton] at hgood
  refine ⟨2*u-j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega, by omega⟩

end ArrayTransfer
end TerminalDensity.LocalAdd
