module
public import CommutingLifts.FusionCharactersExchange

/-!
# Strip sizes and agreement are exchange properties
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCharacters

open Finset
open scoped Classical

/-- A strip with at most m rows and prescribed size. -/
structure Step (m : ℕ) (r : ℤ) (x y : Row) : Prop where
  hor : Horizontal x y
  base : ∀ j ≥ m, x j = 0
  stop : ∀ j ≥ m, y j = 0
  size : mass x y m = r

namespace Step

variable {m : ℕ} {r s : ℤ} {x y z : Row}

theorem overlap_end (a : Step m r x y) (b : Step m s y z) :
    before (overlap x z) m = 0 := by
  cases m with
  | zero => rfl
  | succ m =>
    change max (z (m+1) - x m) 0 = 0
    have h₁ := (a.hor m).2
    have h₂ := b.stop (m+1) le_rfl
    have h₃ := a.stop (m+1) le_rfl
    omega

theorem swap (a : Step m r x y) (b : Step m s y z) :
    Step m s x (toggle x y z) ∧ Step m r (toggle x y z) z := by
  obtain ⟨ha,hb⟩ := toggle_horizontal a.hor b.hor
  have tail (j : ℕ) (hj : j ≥ m) : toggle x y z j = 0 := by
    have h₁ := (ha j).1
    have h₂ := (hb j).1
    have h₃ := a.base j hj
    have h₄ := b.stop j hj
    omega
  refine ⟨⟨ha, a.base, tail, ?_⟩, ⟨hb, tail, b.stop, ?_⟩⟩
  · rw [mass_first, b.size, a.overlap_end b, add_zero]
  · rw [mass_second, a.size, a.overlap_end b, sub_zero]

end Step

variable {n : ℕ} {T U : Grid}

theorem Tiled.step (h : Tiled n T) (m : ℕ) (α β : Row) :
    Exchange n (fun i j => Step m (α i) (T i j) (T (i+1) j))
      (fun i j => Step m (β j) (T i j) (T i (j+1))) := by
  intro i j hij hi
  dsimp only
  have u := h hi (show j < n by omega)
  constructor
  · rintro ⟨a,b⟩
    rw [show T i (j+1) = _ from u]
    exact a.swap b
  · rintro ⟨a,b⟩
    rw [u.flip]
    exact a.swap b

theorem Tiled.agree (h : Tiled n T) (k : Tiled n U) :
    Exchange n (fun i j => T i j = U i j ∧ T (i+1) j = U (i+1) j)
      (fun i j => T i j = U i j ∧ T i (j+1) = U i (j+1)) := by
  intro i j hij hi
  have a := h hi (show j < n by omega)
  have b := k hi (show j < n by omega)
  constructor
  · rintro ⟨⟨x,y⟩,_,z⟩
    have u : T i (j+1) = U i (j+1) := by
      rw [show T i (j+1) = _ from a, show U i (j+1) = _ from b, x, y, z]
    exact ⟨⟨x,u⟩,u,z⟩
  · rintro ⟨⟨x,y⟩,_,z⟩
    have u : T (i+1) j = U (i+1) j := by rw [a.flip, b.flip, x, y, z]
    exact ⟨⟨x,u⟩,u,z⟩

end FusionCharacters

end
end CommutingLifts
