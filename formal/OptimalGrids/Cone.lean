import BoundedRemainder.Information

/-! Diameter contraction on an integer carry triangle and coding a
collection of labels, without any independence assumptions. -/

noncomputable section

namespace OptimalGrids

open Finset BoundedRemainder

def carry (a : ℝ) (X : ℕ → ℕ → ℝ) (i j : ℕ) :=
  a*X (i+1) j - X i (j+1) + X i j

theorem cone_diameter {a : ℝ} (ha : 0 < a) {n : ℕ} {X Y : ℕ → ℕ → ℝ}
    (h₀ : ∀ j ≤ n, |X 0 j - Y 0 j| ≤ 1)
    (hc : ∀ i j, i+j < n → carry a X i j = carry a Y i j) :
    |X n 0 - Y n 0| ≤ (2/a)^n := by
  have h (i : ℕ) : ∀ j, i+j ≤ n → |X i j - Y i j| ≤ (2/a)^i := by
    induction i with
    | zero =>
      intro j h
      simpa using h₀ j (by omega)
    | succ i ih =>
      intro j h
      have he := hc i j (by omega)
      unfold carry at he
      have h₁ := (abs_le.mp (ih (j+1) (by omega)))
      have h₂ := (abs_le.mp (ih j (by omega)))
      rw [pow_succ, ← mul_div_assoc, le_div_iff₀ ha, mul_comm _ a]
      nth_rw 1 [← abs_of_pos ha]
      rw [← abs_mul, abs_le]
      constructor <;> linarith
  exact h n 0 (by omega)

variable {Ω ι : Type*} {s : Finset Ω} {w : Ω → ℝ} [DecidableEq ι]

def restricted (L : Finset ι) (f : ι → Ω → ℤ) (x : Ω) (i : ι) :=
  if i ∈ L then f i x else 0

theorem label_cost (hw : ∀ x ∈ s, 0 < w x) [Fintype ι]
    (f : ι → Ω → ℤ) (L : Finset ι) :
    entropy s w (restricted L f) ≤ ∑ i ∈ L, entropy s w (f i) := by
  induction L using Finset.induction_on with
  | empty =>
    have hz : entropy s w (restricted ∅ f) = 0 := by
      refine sum_eq_zero fun x _ => ?_
      have he : cell s (restricted ∅ f) (restricted ∅ f x) = s := by
        simp only [cell, filter_eq_self]
        intro y _
        funext i
        simp [restricted]
      rw [he, sub_self, mul_zero]
    rw [hz, sum_empty]
  | @insert i L hi ih =>
    rw [sum_insert hi]
    refine le_trans ?_ ((entropy_pair_upper hw (f i) (restricted L f)).trans
      (add_le_add_right ih _))
    apply entropy_mono hw
    intro x _ y _ he
    funext j
    by_cases hji : j = i
    · subst j
      simpa [restricted] using (Prod.mk.inj he).1
    · simpa [restricted, hji] using congrFun (Prod.mk.inj he).2 j

theorem coded_grid (hw : ∀ x ∈ s, 0 < w x) (hn : mass s w = 1) [Fintype ι]
    (f : ι → Ω → ℤ) (L : Finset ι) {c : ℝ}
    (hc : ∀ i ∈ L, entropy s w (f i) ≤ c)
    (grid extra : Ω → ℕ) {M : ℕ} (hm : 0 < M)
    (he : ∀ x ∈ s, extra x < M)
    (hdet : ∀ x ∈ s, ∀ y ∈ s, (∀ i ∈ L, f i x = f i y) →
      extra x = extra y → grid x = grid y) :
    entropy s w grid ≤ (L.card:ℝ)*c + Real.log M := by
  have hd : ∀ x ∈ s, ∀ y ∈ s, restricted L f x = restricted L f y →
      extra x = extra y → grid x = grid y := by
    intro x hx y hy h
    apply hdet x hx y hy
    intro i hi
    simpa [restricted, hi] using congrFun h i
  have h := refine_upper hw _ _ _ hm he hd
  rw [hn, one_mul] at h
  have hh := sum_le_sum hc
  rw [sum_const, nsmul_eq_mul] at hh
  exact h.trans (add_le_add_left ((label_cost hw f L).trans hh) _)

end OptimalGrids
