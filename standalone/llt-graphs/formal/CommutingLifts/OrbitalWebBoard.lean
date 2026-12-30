module
public import CommutingLifts.OrbitalWebFactor
public import Mathlib.Data.Fintype.Perm

/-!
# Coefficient board for adjacent arcs and its factorial threshold
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace OrbitalWeb

open Finset
open scoped Classical

namespace Board

variable {r s : ℕ}

/-- One-based cut positions, indexed by zero-based labels. -/
def allowed (r : ℕ) (c : Fin s → ℕ) (σ : Equiv.Perm (Fin s)) :=
  ∀ i, i.val < c (σ i) ∧ c (σ i) ≤ i.val+r

def count (r : ℕ) (c : Fin s → ℕ) :=
  #{σ : Equiv.Perm (Fin s) | allowed r c σ}

theorem bound (r : ℕ) (c : Fin s → ℕ) : count r c ≤ s.factorial := by
  simpa [count, Fintype.card_perm] using
    (card_filter_le univ (allowed r c))

theorem full (r : ℕ) (c : Fin s → ℕ) :
    count r c = s.factorial ↔ ∀ j, s ≤ c j ∧ c j ≤ r := by
  have hc : #(univ : Finset (Equiv.Perm (Fin s))) = s.factorial := by
    rw [card_univ, Fintype.card_perm, Fintype.card_fin]
  unfold count
  rw [← hc, card_filter_eq_iff]
  constructor
  · intro h j
    have hit (i : Fin s) : i.val < c j ∧ c j ≤ i.val+r := by
      simpa using h (Equiv.swap i j) (mem_univ _) i
    have hj := j.isLt
    have hu := hit ⟨s-1, by omega⟩
    have hl := hit ⟨0, by omega⟩
    dsimp at hu hl
    omega
  · intro h σ _ i
    have := h (σ i)
    omega

def separated (c : Fin s → ℕ) :=
  ∀ i j, i.val < j.val → c i + 2 ≤ c j

theorem spread (c : Fin s → ℕ) (h : separated c) (i j : Fin s)
    (hij : i.val ≤ j.val) :
    c i + 2*(j.val - i.val) ≤ c j := by
  obtain _|s := s
  · exact Fin.elim0 i
  induction j using Fin.induction with
  | zero =>
    have : i = 0 := Fin.ext (by simpa using hij)
    subst i
    simp
  | succ j ih =>
    rcases hij.eq_or_lt with he|ht
    · rw [Fin.ext he]
      simp
    · have h₁ := ih (by simp only [Fin.val_castSucc, Fin.val_succ] at *; omega)
      have h₂ := h j.castSucc j.succ (by simp)
      simp only [Fin.val_castSucc, Fin.val_succ] at *
      omega

theorem sharp (hs : 0 < s) :
    (∃ c : Fin s → ℕ, separated c ∧ count r c = s.factorial) ↔ 3*s ≤ r+2 := by
  constructor
  · rintro ⟨c,hc,hn⟩
    have h₀ := (full _ _).mp hn ⟨0,hs⟩
    have h₁ := (full _ _).mp hn ⟨s-1,by omega⟩
    have h₂ := spread c hc ⟨0,hs⟩ ⟨s-1,by omega⟩ (by simp)
    dsimp at h₂
    omega
  · intro h
    refine ⟨fun i => s + 2*i.val, ?_, (full _ _).mpr ?_⟩
    · intro i j hij
      dsimp
      omega
    · intro j
      have hj := j.isLt
      omega

theorem packed {h : ℕ} (hh : 0 < h) (c : Fin h → ℕ)
    (hc : separated c) (l : ℕ)
    (ha : ∀ j, l ≤ c j ∧ c j + 2 ≤ l + 2*h) :
    c ⟨0,hh⟩ = l ∧ c ⟨h-1,by omega⟩ + 2 = l + 2*h := by
  have h₀ := ha ⟨0,hh⟩
  have h₁ := ha ⟨h-1,by omega⟩
  have h₂ := spread c hc ⟨0,hh⟩ ⟨h-1,by omega⟩ (by simp)
  dsimp at h₂
  omega

end Board

end OrbitalWeb

end
end CommutingLifts
