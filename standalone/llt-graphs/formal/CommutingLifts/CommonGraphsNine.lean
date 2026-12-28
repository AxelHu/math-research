module
public import CommutingLifts.CommonGraphsWeights

/-!
# Separation for all short first rows
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

namespace Net
open scoped Classical

variable {V : Type} {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

variable {n : ℕ} {P : Bag (Fin n) R}

theorem Full.short (h : Full P 3) (hn : 7 ≤ n) (hu : n ≤ 9) : False := by
  have he : P.mass (fun G => G.marked univ 2 +
          (23 * hit (G.size univ) 3 + 14 * hit (G.size univ) 4)) ≤
      P.mass (fun G => 4 * G.removed univ 2 + 2 * G.removed univ 3) :=
    Bag.mono_mass (fun i => (h.deck (by omega) i).listed.small (by simpa) (by simpa))
  obtain ⟨e₂,e₃⟩ := h.deleted hn
  obtain ⟨s₃,s₄⟩ := h.sizes hn
  simp only [Bag.mass_add,Bag.mass_scale,h.marking (by omega),e₂,e₃,s₃,s₄] at he
  have bad : n.choose 2 + (23*1 + 14*1) ≤ 4*n + 2*(n*2) := by exact_mod_cast he
  rcases show n=7 ∨ n=8 ∨ n=9 by omega with rfl|rfl|rfl <;> revert bad <;> decide

end Net

end CommonGraphs

end
end CommutingLifts
