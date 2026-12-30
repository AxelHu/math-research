module
public import CommutingLifts.PetersonJetsPacking
public import Mathlib.Data.Finset.Max

/-!
# Strict Bott bound for every nonempty Young diagram
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PetersonJets

open Finset
open scoped Classical

namespace Packing

def Young (D : Finset (ℕ × ℕ)) : Prop :=
  ∀ ⦃i j l m⦄, (i,j) ∈ D → l ≤ i → m ≤ j → (l,m) ∈ D

variable {D : Finset (ℕ × ℕ)}

theorem corner (hD : Young D) (h : D.Nonempty) :
    ∃ i j, (i,j) ∈ D ∧ size D Prod.fst i = j+1 ∧ size D Prod.snd j = i+1 := by
  obtain ⟨⟨i,j⟩, hij, hm⟩ := D.exists_max_image (fun a => a.1 + a.2) h
  refine ⟨i, j, hij, ?_, ?_⟩
  · have hr : D.filter (fun a => a.1 = i) = {i} ×ˢ range (j+1) := by
      ext ⟨a,b⟩
      simp only [mem_filter, mem_product, mem_singleton, mem_range]
      constructor
      · rintro ⟨ha, rfl⟩
        have hx : a + b ≤ a + j := hm (a,b) ha
        exact ⟨rfl, by omega⟩
      · rintro ⟨rfl, hb⟩
        exact ⟨hD hij le_rfl (Nat.le_of_lt_succ hb), rfl⟩
    unfold size
    rw [hr]
    simp
  · have hc : D.filter (fun a => a.2 = j) = range (i+1) ×ˢ {j} := by
      ext ⟨a,b⟩
      simp only [mem_filter, mem_product, mem_singleton, mem_range]
      constructor
      · rintro ⟨ha, rfl⟩
        have hx : a + b ≤ i + b := hm (a,b) ha
        exact ⟨by omega, rfl⟩
      · rintro ⟨ha, rfl⟩
        exact ⟨hD hij (Nat.le_of_lt_succ ha) le_rfl, rfl⟩
    unfold size
    rw [hc]
    simp

/-- Write the middle and opposite-sign inversions explicitly. The two
same-sign parts use the actual sets of absolute values on the other side. -/
def length (D : Finset (ℕ × ℕ)) (s t u v : ℕ) (R L : Finset ℕ) :=
  s*t + s + t +
    (∑ i ∈ range s, cross (size D Prod.fst) u R i) +
    (∑ j ∈ range t, cross (size D Prod.snd) v L j)

theorem strict {s t u v : ℕ} {R L : Finset ℕ}
    (hD : Young D) (h : D.Nonempty)
    (hL : Block (size D Prod.fst) s u R)
    (hR : Block (size D Prod.snd) t v L)
    (hne : ∀ i j, (i,j) ∈ D →
      u+v+i+j+2 ≠ size D Prod.fst i + size D Prod.snd j) :
    length D s t u v R L < D.card := by
  have h₀ : 0 < u+v := by
    obtain ⟨i,j,hij,hr,hc⟩ := corner hD h
    have := hne i j hij
    omega
  have h₁ := hL.total
  have h₂ := hR.total
  have h₃ := overlap D s t
  unfold length
  rcases lt_trichotomy s t with hst|hst|hst
  · nlinarith [Nat.mul_pos (show 0 < t-s by omega) (show 0 < t-s by omega),
      Nat.sub_add_cancel hst.le, Nat.mul_pos (show 0 < t-s by omega) (by omega : 0 < t)]
  · subst t
    by_cases hs : s = 0
    · subst s
      simpa using card_pos.mpr h
    nlinarith [Nat.mul_pos (Nat.pos_of_ne_zero hs) h₀]
  · nlinarith [Nat.mul_pos (show 0 < s-t by omega) (show 0 < s-t by omega),
      Nat.sub_add_cancel hst.le, Nat.mul_pos (show 0 < s-t by omega) (by omega : 0 < s)]

end Packing

end PetersonJets

end
end CommutingLifts
