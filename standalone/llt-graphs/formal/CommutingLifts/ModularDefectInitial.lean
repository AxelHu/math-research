module
public import CommutingLifts.ModularDefectBallot
public import CommutingLifts.ModularDefectFour

/-!
# The two column products as tests on the first four tableau labels
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace ModularDefect

open Finset Module
open scoped Classical

open Equiv Cumulants Cumulants.Alternant

namespace Tableau

variable {n m : ℕ} {lam : Fin m → ℕ}
    {w u : Fin n → Fin m} {σ : Perm (Fin m)}
    {c : Fin n} {a b : Fin m} {S : Finset (Fin n × Fin n)}


theorem forced_test (ha : Antitone lam) (S : Finset (Fin n × Fin n))
    (f : (Fin n → Fin m) → ℤ) (hf : ∀ w, f w = if Forced S w then 1 else 0) :
    Board.readScore n lam f = ∑ w : Fin n → Fin m with Ballot lam w, f (reverse w) := by
  rw [Board.readScore_apply,signed_sum]
  trans ∑ p ∈ terms lam S, sign p.1
  · rw [terms,sum_filter]
    apply sum_congr rfl
    intro p _
    rw [hf]
    split_ifs <;> simp_all
  rw [prescribed ha,sum_filter,sum_filter]
  let d : Perm (Fin n → Fin m) := ⟨reverse,reverse,reverse_reverse,reverse_reverse⟩
  apply Fintype.sum_equiv d
  intro w
  change _ = if Ballot lam (reverse w) then f (reverse (reverse w)) else 0
  rw [← std_iff,reverse_reverse,hf]
  split_ifs <;> grind

def x₀ (H : 4 ≤ n) : Fin n := ⟨0,by omega⟩
def x₁ (H : 4 ≤ n) : Fin n := ⟨1,by omega⟩
def x₂ (H : 4 ≤ n) : Fin n := ⟨2,by omega⟩
def x₃ (H : 4 ≤ n) : Fin n := ⟨3,by omega⟩

variable (H : 4 ≤ n)

def pairs (w : Fin n → Fin m) : ℤ :=
  if w (x₀ H) < w (x₁ H) ∧ w (x₂ H) < w (x₃ H) then 1 else 0

def three (w : Fin n → Fin m) : ℤ :=
  if w (x₀ H) < w (x₁ H) ∧ w (x₁ H) < w (x₂ H) then 1 else 0

theorem pairs_formula (ha : Antitone lam) :
    Board.readScore n lam (Board.twoPairs (x₃ H).rev (x₂ H).rev (x₁ H).rev (x₀ H).rev) =
    ∑ w : Fin n → Fin m with Ballot lam w, pairs H w := by
  let S : Finset (Fin n × Fin n) := {((x₃ H).rev,(x₂ H).rev),((x₁ H).rev,(x₀ H).rev)}
  rw [forced_test ha S]
  · apply sum_congr rfl
    intro w _
    simp only [Board.twoPairs,pairs,reverse_at,Fin.rev_rev]
    split_ifs <;> omega
  · intro w
    have h₁ : (x₃ H).rev.val+1 = (x₂ H).rev.val := by simp [Fin.val_rev,x₃,x₂]; omega
    have h₀ : (x₁ H).rev.val+1 = (x₀ H).rev.val := by simp [Fin.val_rev,x₁,x₀]; omega
    simp [Board.twoPairs,S,Forced,h₀,h₁,-Fin.val_rev]

theorem three_formula (ha : Antitone lam) :
    Board.readScore n lam (Board.triple (x₂ H).rev (x₁ H).rev (x₀ H).rev) =
    ∑ w : Fin n → Fin m with Ballot lam w, three H w := by
  let S : Finset (Fin n × Fin n) := {((x₂ H).rev,(x₁ H).rev),((x₁ H).rev,(x₀ H).rev)}
  rw [forced_test ha S]
  · apply sum_congr rfl
    intro w _
    simp only [Board.triple,three,reverse_at,Fin.rev_rev]
    split_ifs <;> omega
  · intro w
    have h₁ : (x₂ H).rev.val+1 = (x₁ H).rev.val := by simp [Fin.val_rev,x₂,x₁]; omega
    have h₀ : (x₁ H).rev.val+1 = (x₀ H).rev.val := by simp [Fin.val_rev,x₁,x₀]; omega
    simp [Board.triple,S,Forced,h₀,h₁,-Fin.val_rev]

end Tableau

end ModularDefect

end
end CommutingLifts
