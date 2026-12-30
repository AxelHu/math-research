module
public import CommutingLifts.BalancedFusionStrip

/-!
# Exact cancellation of the new inversions against the minimum
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace BalancedFusion

open Finset Module Cumulants
open scoped Classical

open ColorTable Equiv
variable {V C T L : Type*} [LinearOrder V] [LinearOrder C] [LinearOrder T]
  [LinearOrder L] {g : Grid V C T} {p : Pairs T} {S : Finset V}

namespace Strip
variable [Fintype V]

/-- Only attacks with both endpoints still present are counted. -/
def cost (g : Grid V C T) (p : Pairs T) (S : Finset V) (w : V → L) :=
  #{e : V × V | g.original p e.1 e.2 ∧ w e.2 < w e.1 ∧ e.1 ∉ S ∧ e.2 ∉ S}

variable {w : V → L}

theorem offset (h : Strip g p S) (hw : Largest S w) :
    g.attacks w p + cost g p S g.level = g.attacks g.level p + cost g p S w := by
  simp only [Grid.attacks, cost, Finset.card_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  rintro ⟨u,v⟩ _
  by_cases ha : g.original p u v
  · by_cases hs : u ∈ S ∨ v ∈ S
    · have he := h.agrees hw ha hs
      rcases hs with e|e <;> simp [ha, he, e]
    push Not at hs
    simp [ha, hs.1, hs.2, add_comm]
  simp [ha]

theorem normalized [Fintype C] (h : Strip g p S) (hw : Largest S w) :
    g.inv w p - g.minimum p = cost g p S w - cost g p S g.level := by
  have e := h.offset hw
  have hmin : g.minimum p = g.attacks g.level p := g.inv_eq g.level p
  rw [hmin, g.inv_eq]
  omega

def fill (S : Finset V) (w : V → ℕ) (u : V) :=
  if u ∈ S then univ.sup w + 1 + #(S.filter (u < ·)) else w u

theorem fill_largest (S : Finset V) (w : V → ℕ) : Largest S (fill S w) := by
  constructor
  · intro v hv u hu
    rw [fill, fill, ite_eq_left hv, ite_eq_right hu]
    have h : w u ≤ univ.sup w := Finset.le_sup (f := w) (mem_univ u)
    omega
  · intro u hu v hv he
    rw [fill, fill, ite_eq_left hu, ite_eq_left hv]
    apply Nat.add_lt_add_left
    apply Finset.card_lt_card
    constructor
    · intro j hj
      obtain ⟨a,b⟩ := mem_filter.mp hj
      exact mem_filter.mpr ⟨a,he.trans b⟩
    intro ha
    have hm : v ∈ S.filter (v < ·) := ha (mem_filter.mpr ⟨hv,he⟩)
    exact lt_irrefl v (mem_filter.mp hm).2

theorem fill_old {a : V → ℕ} (ha : Remaining g S a) : Remaining g S (fill S a) := by
  constructor
  · intro u v e hu hv
    simpa only [fill, ite_eq_right hu, ite_eq_right hv] using ha.vert u v e hu hv
  · intro u v e hu hv
    simpa only [fill, ite_eq_right hu, ite_eq_right hv] using ha.horiz u v e hu hv

theorem fill_cost (g : Grid V C T) (p : Pairs T) (S : Finset V) (a : V → ℕ) :
    cost g p S (fill S a) = cost g p S a := by
  unfold cost
  apply congrArg Finset.card
  apply Finset.filter_congr
  rintro ⟨u,v⟩ _
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [fill,hu,hv]

theorem minimum [Fintype C] (h : Strip g p S) :
    IsLeast {n | ∃ w : V → ℕ, Remaining g S w ∧ cost g p S w = n}
      (cost g p S g.level) := by
  refine ⟨⟨g.level, ⟨fun u v e _ _ => g.canonical.vert u v e,
    fun u v e _ _ => g.canonical.horiz u v e⟩, rfl⟩,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  have ha := fill_largest S w
  have he := h.offset ha
  have hb := (g.true_minimum p).2 ⟨fill S w,h.valid ha (fill_old hw),rfl⟩
  have hc : g.minimum p = g.attacks g.level p := g.inv_eq g.level p
  rw [fill_cost] at he
  omega

end Strip

end BalancedFusion

end
end CommutingLifts
