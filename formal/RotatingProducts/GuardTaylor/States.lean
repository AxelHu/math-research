import RotatingProducts.GuardTaylor.Vanishing
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Basic

/-! Matrix recurrences for the differences of translations on one branch.
A i represents the inverse linear action in step i. -/

noncomputable section

namespace GuardTaylor

open Finset MvPowerSeries Matrix

variable {σ K β : Type*} [Fintype β]

section General

variable {R : Type*} [CommRing R]

/-- State after i steps. The input at position i produces state i+1. -/
def state (A : ℕ → Matrix β β R) (Δ : ℕ → β → R) : ℕ → β → R
  | 0 => 0
  | i + 1 => A i *ᵥ (state A Δ i + Δ i)

theorem state_zero (A : ℕ → Matrix β β R) (Δ : ℕ → β → R) (i : ℕ)
    (h : ∀ j, j < i → Δ j = 0) : state A Δ i = 0 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [state, ih (fun j hj => h j (Nat.lt_succ_of_lt hj)), h i (Nat.lt_succ_self i)]
    simp

theorem first_state (A : ℕ → Matrix β β R) (Δ : ℕ → β → R) (i : ℕ)
    (h : ∀ j, j < i → Δ j = 0) : state A Δ (i+1) = A i *ᵥ Δ i := by
  rw [state, state_zero A Δ i h, zero_add]

theorem first_state_ne [DecidableEq β] (A : ℕ → Matrix β β R) (Δ : ℕ → β → R) (i : ℕ)
    (h : ∀ j, j < i → Δ j = 0) (hi : Δ i ≠ 0)
    (hinv : ∃ B, B * A i = 1) : state A Δ (i+1) ≠ 0 := by
  obtain ⟨B, hB⟩ := hinv
  rw [first_state _ _ _ h]
  intro he
  have h0 := congrArg (fun v => B *ᵥ v) he
  simp only [mulVec_mulVec, hB, one_mulVec, mulVec_zero] at h0
  exact hi h0

end General

variable [CommRing K] {N s : ℕ}
    {A : ℕ → Matrix β β (MvPowerSeries σ K)}
    {Δ : ℕ → β → MvPowerSeries σ K}

/-- Specialize every matrix to its constant term. -/
def center (A : ℕ → Matrix β β (MvPowerSeries σ K)) :=
  fun i => (A i).map constantCoeff

/-- Take the same coefficient in every vector and at every step. -/
def extract (d : σ →₀ ℕ) (Δ : ℕ → β → MvPowerSeries σ K) :=
  fun i j => coeff d (Δ i j)

/-- Each state vanishes through every degree that vanishes for
all the differences up to the specified length. -/
theorem state_below (h : ∀ i, i < N → ∀ j, Below s (Δ i j))
    (i : ℕ) (hi : i ≤ N) (j : β) : Below s (state A Δ i j) := by
  induction i generalizing j with
  | zero => exact below_zero
  | succ i ih =>
    rw [state]
    change Below s (∑ k, A i j k * (state A Δ i k + Δ i k))
    refine below_sum ?_
    intro k _
    exact ((ih (by omega) k).add (h i hi k)).mul_left _

/-- The complete recurrence of the leading coefficient, through all
positions up to and including the final state. -/
theorem state_leading (h : ∀ i, i < N → ∀ j, Below s (Δ i j))
    {d : σ →₀ ℕ} (hd : Finsupp.degree d = s) (i : ℕ) (hi : i ≤ N) :
    extract d (state A Δ) i = state (center A) (extract d Δ) i := by
  induction i with
  | zero =>
    funext j
    exact map_zero _
  | succ i ih =>
    have hlt : i < N := hi
    funext j
    unfold extract
    rw [state, state]
    change coeff d (∑ k, A i j k * (state A Δ i k + Δ i k)) = _
    rw [map_sum]
    unfold Matrix.mulVec dotProduct
    refine sum_congr rfl ?_
    intro k _
    have hv := (state_below (A := A) h i hlt.le k).add (h i hlt k)
    rw [hv.leading _ hd, map_add]
    have eq := congrFun (ih hlt.le) k
    unfold extract at eq
    rw [eq]
    rfl

theorem center_invertible [DecidableEq β] {i : ℕ} (hinv : ∃ B, B * A i = 1) :
    ∃ B, B * center A i = 1 := by
  obtain ⟨B, hB⟩ := hinv
  let φ := (constantCoeff (σ := σ) (R := K)).mapMatrix (m := β)
  refine ⟨φ B, ?_⟩
  change φ B * φ (A i) = 1
  rw [← map_mul, hB, map_one]

end GuardTaylor
