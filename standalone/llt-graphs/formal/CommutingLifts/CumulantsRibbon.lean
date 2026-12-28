module
public import CommutingLifts.CumulantsPartitions

/-!
# Labeled ribbon paths from arbitrary column lengths and descent sets
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace Cumulants

namespace Ribbon
open Finset
open scoped Classical

variable {T : Type*} {h : T → ℕ}

abbrev Box (h : T → ℕ) := (t : T) × Fin (h t)

/-- The bit at j encodes the step from zero-based height j to j+1. -/
structure Mask (h : T → ℕ) where
  up : T → ℕ → Prop
  bound : ∀ t j, up t j → j+1 < h t

namespace Mask

@[ext] theorem ext {a b : Mask h} (e : ∀ t j, a.up t j ↔ b.up t j) : a = b := by
  cases a
  cases b
  congr
  exact funext fun t => funext fun j => propext (e t j)

instance [Fintype T] : Fintype (Mask h) := by
  apply Fintype.ofInjective (fun m : Mask h => fun b : Box h => decide (m.up b.1 b.2.val))
  intro a b e
  apply ext
  intro t j
  by_cases hj : j < h t
  · simpa using congrFun e (⟨t,⟨j,hj⟩⟩ : Box h)
  · exact iff_of_false (fun ha => hj (Nat.lt_of_succ_lt (a.bound t j ha)))
      (fun hb => hj (Nat.lt_of_succ_lt (b.bound t j hb)))

variable (m : Mask h)

def y (t : T) : ℕ → ℤ
  | 0 => 0
  | j+1 => y t j + if m.up t j then 1 else 0
def x (t : T) (j : ℕ) := m.y t j - (j : ℤ)

theorem slopes (t : T) {i j : ℕ} (e : i ≤ j) :
    m.y t i ≤ m.y t j ∧ m.x t j ≤ m.x t i := by
  induction j, e using Nat.le_induction with
  | base => exact ⟨le_rfl,le_rfl⟩
  | succ j _ ih =>
    unfold x at *
    rw [y]
    split <;> omega

theorem intermediate (t : T) (i j : Fin (h t)) (a b : ℤ)
    (h₁ : m.x t i ≤ a) (h₂ : a ≤ m.x t j)
    (h₃ : m.y t i ≤ b) (h₄ : b ≤ m.y t j) :
    ∃ k : Fin (h t), m.x t k = a ∧ m.y t k = b := by
  rcases le_total i.val j.val with e|e
  · have f := m.slopes t e
    let k : Fin (h t) := ⟨(b-a).toNat,by unfold x at *; omega⟩
    have z : i.val ≤ k.val ∧ k.val ≤ j.val := by dsimp [k]; unfold x at *; omega
    have u := m.slopes t z.1
    have v := m.slopes t z.2
    have w : k.val = (b-a).toNat := rfl
    exact ⟨k,by unfold x at *; omega,by unfold x at *; omega⟩
  · have f := m.slopes t e
    let k : Fin (h t) := ⟨(b-a).toNat,by unfold x at *; omega⟩
    have z : j.val ≤ k.val ∧ k.val ≤ i.val := by dsimp [k]; unfold x at *; omega
    have u := m.slopes t z.1
    have v := m.slopes t z.2
    have w : k.val = (b-a).toNat := rfl
    exact ⟨k,by unfold x at *; omega,by unfold x at *; omega⟩

def skew : Skew (Box h) T where
  tag b := b.1
  x b := m.x b.1 b.2
  y b := m.y b.1 b.2
  unique := by
    rintro ⟨t,i⟩ ⟨_,j⟩ rfl hx hy
    congr
    apply Fin.ext
    change m.x t i = m.x t j at hx
    change m.y t i = m.y t j at hy
    unfold x at hx
    omega
  rectangle := by
    rintro ⟨t,i⟩ ⟨_,j⟩ rfl a b hx hz hy hw
    obtain ⟨k,hk,he⟩ := m.intermediate t i j a b hx hz hy hw
    exact ⟨⟨t,k⟩,rfl,hk,he⟩

end Mask
end Ribbon

end Cumulants

end
end CommutingLifts
