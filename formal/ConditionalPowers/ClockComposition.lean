import ConditionalPowers.OrdinaryStop
import Mathlib.Tactic

/-! The actual shortest-prefix parser composes across successive
clock intervals, including the case where the initial residual
delay already covers the entire next interval. -/
noncomputable section
namespace ConditionalPowers.ClockComposition
open Finset OrdinaryStop

variable {A : Type*}

def drop (z : ℕ→A) (n : ℕ) : ℕ→A := fun i=>z (n+i)

theorem elapsed_add (d : A→ℝ) (z : ℕ→A) (n m : ℕ) :
    elapsed d z (n+m)=elapsed d z n+elapsed d (drop z n) m := by
  unfold elapsed drop
  exact Finset.sum_range_add (fun i=>d (z i)) n m

theorem cut_before_not_hit (d : A→ℝ) (t : ℝ) (N : ℕ)
    (hN : ∀ x,t≤elapsed d x N) (z : ℕ→A) {i : ℕ}
    (hi : i<cutIndex d t N hN z) : ¬t≤elapsed d z i := by
  dsimp only [cutIndex] at hi
  exact Nat.find_min _ hi

theorem cut_eq_of_first (d : A→ℝ) (t : ℝ) (N : ℕ) (hN : ∀ x,t≤elapsed d x N)
    (z : ℕ→A) (i : ℕ) (hh : t≤elapsed d z i) (hm : ∀ j < i, ¬t≤elapsed d z j) :
    cutIndex d t N hN z=i := by
  have h₁ : cutIndex d t N hN z≤ i := Nat.find_min' _ hh
  have h₂ : i≤cutIndex d t N hN z :=
    le_of_not_gt fun h=>hm _ h (cutIndex_hits d t N hN z)
  exact h₁.antisymm h₂

theorem cut_covered (d : A→ℝ) {t : ℝ} (ht : t≤0) (N : ℕ)
    (hN : ∀ x,t≤elapsed d x N) (z : ℕ→A) :
    cutIndex d t N hN z=0 :=
  cut_eq_of_first d t N hN z 0 (by simpa only [elapsed,range_zero,sum_empty] using ht)
    (fun i hi=>False.elim (Nat.not_lt_zero i hi))

theorem cut_composes
    (d : A→ℝ) (z : ℕ→A) {t u : ℝ} (hu : 0≤u)
    (N M S : ℕ) (hN : ∀ x,t≤elapsed d x N)
    (hS : ∀ x,t+u≤elapsed d x S)
    (hM : ∀ x,t+u-elapsed d z (cutIndex d t N hN z)≤elapsed d x M) :
    let n := cutIndex d t N hN z
    let m := cutIndex d (t+u-elapsed d z n) M hM (drop z n)
    cutIndex d (t+u) S hS z=n+m := by
  dsimp only
  let n := cutIndex d t N hN z
  let r := t+u-elapsed d z n
  let m := cutIndex d r M hM (drop z n)
  change cutIndex d (t+u) S hS z=n+m
  apply cut_eq_of_first
  · rw [elapsed_add]
    have hh := cutIndex_hits d r M hM (drop z n)
    change t+u-elapsed d z n≤elapsed d (drop z n) m at hh
    linarith only [hh]
  · intro i hi hii
    by_cases h₀ : i<n
    · exact (cut_before_not_hit d t N hN z h₀) (le_trans (by linarith only [hu]) hii)
    · have e : n+(i-n)=i := Nat.add_sub_of_le (le_of_not_gt h₀)
      have hlt : i-n<m := by omega
      have h : ¬r≤elapsed d (drop z n) (i-n) := cut_before_not_hit d r M hM _ hlt
      rw [← e,elapsed_add] at hii
      have hr : r≤elapsed d (drop z n) (i-n) := by
        dsimp only [r]
        linarith only [hii]
      exact h hr

/-- Literal code after two stops agrees with the code after the
single total stop, with the second threshold reduced by the first
state's remaining duration. -/
theorem cut_tail_composes
    (d : A→ℝ) (z : ℕ→A) {t u : ℝ} (hu : 0≤u)
    (N M S : ℕ) (hN : ∀ x,t≤elapsed d x N)
    (hS : ∀ x,t+u≤elapsed d x S)
    (hM : ∀ x,t+u-elapsed d z (cutIndex d t N hN z)≤elapsed d x M) :
    let n := cutIndex d t N hN z
    let m := cutIndex d (t+u-elapsed d z n) M hM (drop z n)
    drop (drop z n) m=drop z (cutIndex d (t+u) S hS z) := by
  dsimp only
  rw [cut_composes d z hu N M S hN hS hM]
  funext i
  simp only [drop,Nat.add_assoc]

#print axioms cut_covered
#print axioms cut_composes
#print axioms cut_tail_composes
end ConditionalPowers.ClockComposition
