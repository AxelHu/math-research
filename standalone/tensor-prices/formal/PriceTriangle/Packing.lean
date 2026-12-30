module
public import PriceTriangle.Flags

/-!
# The three-flag inequality

A triple x = y + z gives one extra copy of x in the intersection flag.
Adding its levels to those of the sum flag retains two levels whose sum
is at least the sum of the three original levels.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Triangle
open Finset Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

namespace Flag

def join (P Q : Flag K V) : Flag K V where
  atLevel n := P n ⊔ Q n
  zero := by rw [P.zero,Q.zero,sup_idem]
  anti _ _ h := sup_le_sup (P.anti h) (Q.anti h)

def meet (P Q : Flag K V) : Flag K V where
  atLevel n := P n ⊓ Q n
  zero := by rw [P.zero,Q.zero,inf_idem]
  anti _ _ h := inf_le_inf (P.anti h) (Q.anti h)

variable (A B C : Flag K V)

/-- Sum and common part, merged through N columns. -/
def pack (N : ℕ) : Flag K V :=
  (A.meet (B.join C)).combine (A.join (B.join C)) N

theorem pack_cost [FiniteDimensional K V] (N : ℕ) :
    (A.pack B C N).cost N ≤ A.cost N + B.cost N + C.cost N := by
  apply ((A.meet (B.join C)).combine_cost (A.join (B.join C)) N).trans
  simp only [cost, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  change finrank K ↥(A (i+1) ⊓ (B (i+1) ⊔ C (i+1))) +
    finrank K ↥(A (i+1) ⊔ (B (i+1) ⊔ C (i+1))) ≤ _
  have ha := Submodule.finrank_sup_add_finrank_inf_eq (A (i+1)) (B (i+1) ⊔ C (i+1))
  have hb := Submodule.finrank_sup_add_finrank_inf_eq (B (i+1)) (C (i+1))
  omega

theorem pack_first {N l i j k : ℕ} {x y z : V} (h : x = y+z)
    (hx : x ∈ A i) (hy : y ∈ B j) (hz : z ∈ C k)
    (hl : l ≤ N) (ha : l ≤ i + min j k) : x ∈ A.pack B C N l := by
  have hr : x ∈ B.join C (min j k) := by
    rw [h]
    exact (B.join C (min j k)).add_mem
      (Submodule.mem_sup_left (B.anti (min_le_left j k) hy))
      (Submodule.mem_sup_right (C.anti (min_le_right j k) hz))
  have hi : x ∈ A.meet (B.join C) (min i (min j k)) :=
    ⟨A.anti (min_le_left _ _) hx, (B.join C).anti (min_le_right _ _) hr⟩
  have hs : x ∈ A.join (B.join C) (max i (min j k)) := by
    rcases le_total i (min j k) with hle | hle
    · rw [max_eq_right hle]
      exact Submodule.mem_sup_right hr
    · rw [max_eq_left hle]
      exact Submodule.mem_sup_left hx
  exact Flag.mem_combine _ _ hl (by omega) hi hs

theorem pack_second {N l j : ℕ} {y : V} (hy : y ∈ B j)
    (hl : l ≤ N) (ha : l ≤ j) : y ∈ A.pack B C N l := by
  have h₀ : y ∈ A.meet (B.join C) 0 := by rw [Flag.zero]; trivial
  have hs : y ∈ A.join (B.join C) j :=
    Submodule.mem_sup_right (Submodule.mem_sup_left hy)
  exact Flag.mem_combine _ _ hl (by omega) h₀ hs

theorem pack_third {N l k : ℕ} {z : V} (hz : z ∈ C k)
    (hl : l ≤ N) (ha : l ≤ k) : z ∈ A.pack B C N l := by
  have h₀ : z ∈ A.meet (B.join C) 0 := by rw [Flag.zero]; trivial
  have hs : z ∈ A.join (B.join C) k :=
    Submodule.mem_sup_right (Submodule.mem_sup_right hz)
  exact Flag.mem_combine _ _ hl (by omega) h₀ hs

/-- At complementary positive integer levels either one of the vectors
is in the higher level or the first two belong to the lower level. -/
theorem pack_split {N l h i j k : ℕ} {x y z : V} (he : x = y+z)
    (hx : x ∈ A i) (hy : y ∈ B j) (hz : z ∈ C k)
    (hs : N ≤ i+j+k) (hl : l ≤ h) (hh : h ≤ N) (heq : l+h = N+1) :
    x ∈ A.pack B C N h ∨ y ∈ A.pack B C N h ∨ z ∈ A.pack B C N h ∨
      (x ∈ A.pack B C N l ∧ y ∈ A.pack B C N l) := by
  by_cases ha : h ≤ i + min j k
  · exact Or.inl (A.pack_first B C he hx hy hz hh ha)
  by_cases hb : h ≤ j
  · exact Or.inr (Or.inl (A.pack_second B C hy hh hb))
  by_cases hc : h ≤ k
  · exact Or.inr (Or.inr (Or.inl (A.pack_third B C hz hh hc)))
  have hx' := A.pack_first B C he hx hy hz (hl.trans hh) (by omega)
  refine Or.inr (Or.inr (Or.inr ⟨hx',?_⟩))
  by_cases hby : l ≤ j
  · exact A.pack_second B C hy (hl.trans hh) hby
  have hz' := A.pack_third B C hz (hl.trans hh) (by omega)
  have hsub := (A.pack B C N l).sub_mem hx' hz'
  rwa [he,add_sub_cancel_right] at hsub

/-- Discrete integration of complementary levels. -/
theorem paired_cost [FiniteDimensional K V] (R : Flag K V) {N d : ℕ}
    (lower : ∀ l h : ℕ, l ≤ h → h ≤ N → l+h = N+1 →
      d ≤ finrank K (R l) + finrank K (R h)) :
    N*d ≤ 2 * R.cost N := by
  have paired (i : ℕ) (hi : i ∈ range N) :
      d ≤ finrank K (R (i+1)) + finrank K (R (N-1-i+1)) := by
    have h := mem_range.mp hi
    rcases le_total (i+1) (N-1-i+1) with hle | hle
    · exact lower _ _ hle (by omega) (by omega)
    rw [add_comm]
    exact lower _ _ hle (by omega) (by omega)
  have h := Finset.sum_le_sum paired
  rw [sum_add_distrib, sum_range_reflect (fun i => finrank K (R (i+1))) N] at h
  simp only [sum_const, card_range, smul_eq_mul] at h
  rw [two_mul]
  exact h

end Flag
end PhasePrices.Triangle
