module
public import CommutingLifts.PairedFlagsRows

/-!
# Column reduction by the Newton recurrence
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PairedFlags

open Finset
open scoped Classical

namespace Newton

open PowerSeries Matrix

variable {R ι : Type*} [CommRing R] [DecidableEq ι] [Fintype ι]

def table (c : ℕ → ι → R) (L : ι → ℕ) : Matrix ι ι R :=
  Matrix.of fun i j => c (L j) i

structure Chain (d : ℕ) (z : ι → R) (u : ℕ → R) (c : ℕ → ι → R) : Prop where
  nil : ∀ i, c 0 i = 0
  step : ∀ b < d, ∀ i, (z i - u (b+1)) * c (b+1) i = c b i

variable {d : ℕ} {z : ι → R} {u : ℕ → R} {c : ℕ → ι → R}

/-- Adding the resolvent in one marked column gives itself and a strictly
earlier labelling with the same set of marked columns. -/
theorem det_step (hc : Chain d z u c) (s : Finset ι) {j : ι}
    (hj : j ∉ s) (L : ι → ℕ) (a : ℕ) (ha : L j = a+1) (ha' : a < d) :
    (move z (insert j s) (table c L)).det =
     geo (u (a+1)) * (move z s (table c L)).det +
     (geo (u (a+1)) * X) *
     (move z (insert j s) (table c (Function.update L j a))).det := by
  let M := move z s (table c L)
  let M' := move z (insert j s) (table c (Function.update L j a))
  have h : move z (insert j s) (table c L) =
      M.updateCol j (geo (u (a+1)) • (fun i => M i j) +
        (geo (u (a+1)) * X) • (fun i => M' i j)) := by
    ext i k : 1
    by_cases hk : k = j
    · subst k
      simpa [Matrix.updateCol_apply, M, M', move, table, ha, hj] using
        lower _ _ _ _ (hc.step a ha' i)
    · simp [M, move, hk]
  have h' : M.updateCol j (fun i => M' i j) = M' := by
    ext i k : 1
    by_cases hk : k = j
    · simp [hk]
    · simp [M, M', move, table, hk]
  rw [h, det_updateCol_add, det_updateCol_smul, det_updateCol_smul,
    updateCol_eq_self, h']

theorem det_zero (hc : Chain d z u c) (s : Finset ι)
    (L : ι → ℕ) (j : ι) (hj : L j = 0) :
    (move z s (table c L)).det = 0 := by
  apply Matrix.det_eq_zero_of_column_eq_zero j
  intro i
  simp [move, table, hj, hc.nil]

omit [Fintype ι] in
theorem decrease (L : ι → ℕ) (j : ι) (a : ℕ) (ha : L j = a+1) :
    Function.update L j a < L := by
  apply lt_of_le_of_ne
  · intro i
    by_cases h : i = j
    · simp [h, ha]
    · simp [h]
  · intro he
    have hh := congrFun he j
    simp [ha] at hh

/-- Over any coefficient ring where lower determinants vanish, all marked
resolvents can be evaluated at the chosen column parameters. -/
theorem triangular (hc : Chain d z u c) (s : Finset ι) (L : ι → ℕ)
    (hD : ∀ i, L i ≤ d) (hL : ∀ H < L, (table c H).det = 0) :
    (move z s (table c L)).det =
      (∏ j ∈ s, geo (u (L j))) * C (table c L).det := by
  induction s using Finset.induction_on generalizing L with
  | empty =>
    rw [prod_empty, one_mul, RingHom.map_det]
    congr 1
    ext i j : 1
    simp [move]
  | @insert j s hj ih =>
    generalize he : L j = a
    induction a generalizing L with
    | zero =>
      rw [det_zero hc _ _ j he, prod_insert hj, mul_assoc, ← ih L hD hL,
        det_zero hc _ _ j he, mul_zero]
    | succ a step =>
      have low := decrease L j a he
      have hh := step (Function.update L j a) (fun i => le_trans (low.le i) (hD i))
        (fun H hH => hL H (lt_trans hH low))
        (Function.update_self _ _ _)
      rw [det_step hc s hj L a he (by have := hD j; omega), hh, hL _ low, map_zero, mul_zero, mul_zero,
        add_zero, ih L hD hL, prod_insert hj, he, mul_assoc]

end Newton

end PairedFlags

end
end CommutingLifts
