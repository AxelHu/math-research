module
public import CommutingLifts.CommonGraphsMatching

/-!
# A six-edge graph fails one of the fifteen matching tests
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace CommonGraphs

open Equiv Finset Polynomial

namespace Six

def size (w : Fin 6 → Fin 6 → ℕ) :=
  w 0 1 + w 0 2 + w 0 3 + w 0 4 + w 0 5 +
  (w 1 2 + w 1 3 + w 1 4 + w 1 5) +
  (w 2 3 + w 2 4 + w 2 5) + (w 3 4 + w 3 5) + w 4 5

theorem measure (w : Fin 6 → Fin 6 → ℕ) : internal (one 6) w = size w := by
  simp [internal,one,Fin.sum_univ_succ,size,add_assoc]

def moved (G : Multi 6) (σ : Relabelling) (i j : Fin 6) :=
  edgeValue G.edge (σ i) (σ j)

variable {G : Multi 6}

theorem moved_size (hf : Fits (profile (complete 6) 3) G)
    (h : G.score (one 6) = 6) (σ : Relabelling) : size (moved G σ) = 6 := by
  rw [Multi.score,hf.loopless,zero_add] at h
  rw [← measure]
  exact (internal_rename (one 6) G.edge σ).symm.trans h

theorem moved_bound (hf : Fits (profile (complete 6) 3) G) (σ : Relabelling)
    {i j : Fin 6} (h : i ≠ j) : moved G σ i j ≤ 1 := by
  exact hf.simple (min_lt_max.mpr (σ.injective.ne h))

/-- In the presence of the three matching edges the other twelve
entries in the upper triangle occur in six equal pairs. -/
theorem no_perfect (hf : Fits (profile (complete 6) 3) G) (h : G.score (one 6) = 6)
    (σ : Relabelling) (h₁ : moved G σ 0 1 = 1) (h₂ : moved G σ 2 3 = 1)
    (h₃ : moved G σ 4 5 = 1) : False := by
  let w := moved G σ
  have eq {i j k l : Fin 6} (hij : i ≠ j) (hkl : k ≠ l)
      (hc : w i j + w k l ≠ 1) : w i j = w k l := by
    have ha : w i j ≤ 1 := moved_bound hf σ hij
    have hb : w k l ≤ 1 := moved_bound hf σ hkl
    omega
  have sym (i j : Fin 6) : w i j = w j i := edge_symm _ _ _
  change w 0 1 = 1 at h₁
  change w 2 3 = 1 at h₂
  change w 4 5 = 1 at h₃
  have e₁ : w 0 2 = w 1 3 := by
    have a : w 0 2 + w 1 3 + w 4 5 ≠ 2 := no_two hf ((swap 1 2).trans σ)
    exact eq (by decide) (by decide) (by omega)
  have e₂ : w 0 3 = w 1 2 := by
    have a : w 0 3 + w 2 1 + w 4 5 ≠ 2 := no_two hf ((swap 1 3).trans σ)
    rw [sym 2 1] at a
    exact eq (by decide) (by decide) (by omega)
  have e₃ : w 0 4 = w 1 5 := by
    have a : w 0 4 + w 2 3 + w 1 5 ≠ 2 := no_two hf ((swap 1 4).trans σ)
    exact eq (by decide) (by decide) (by omega)
  have e₄ : w 0 5 = w 1 4 := by
    have a : w 0 5 + w 2 3 + w 4 1 ≠ 2 := no_two hf ((swap 1 5).trans σ)
    rw [sym 4 1] at a
    exact eq (by decide) (by decide) (by omega)
  have e₅ : w 2 4 = w 3 5 := by
    have a : w 0 1 + w 2 4 + w 3 5 ≠ 2 := no_two hf ((swap 3 4).trans σ)
    exact eq (by decide) (by decide) (by omega)
  have e₆ : w 2 5 = w 3 4 := by
    have a : w 0 1 + w 2 5 + w 4 3 ≠ 2 := no_two hf ((swap 3 5).trans σ)
    rw [sym 4 3] at a
    exact eq (by decide) (by decide) (by omega)
  have a : size w = 6 := moved_size hf h σ
  rw [size,h₁,h₂,h₃,e₁,e₂,e₃,e₄,e₅,e₆] at a
  omega

theorem at_most_one (hf : Fits (profile (complete 6) 3) G) (h : G.score (one 6) = 6)
    (σ : Relabelling) : moved G σ 0 1 + moved G σ 2 3 + moved G σ 4 5 ≤ 1 := by
  have h₁ := moved_bound hf σ (show (0:Fin 6) ≠ 1 by decide)
  have h₂ := moved_bound hf σ (show (2:Fin 6) ≠ 3 by decide)
  have h₃ := moved_bound hf σ (show (4:Fin 6) ≠ 5 by decide)
  have hn : moved G σ 0 1 + moved G σ 2 3 + moved G σ 4 5 ≠ 2 := no_two hf σ
  by_contra ha
  exact no_perfect hf h σ (by omega) (by omega) (by omega)

end Six

end CommonGraphs

end
end CommutingLifts
