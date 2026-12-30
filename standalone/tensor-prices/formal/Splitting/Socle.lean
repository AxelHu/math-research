module
public import Splitting.Square

/-!
# The rank functional and the sharp integral obstruction
-/

@[expose] public section

namespace PhasePrices.Splitting
noncomputable section


def high (x : Weight) := max 0 (max x.1 x.2)
def low (x : Weight) := min 0 (min x.1 x.2)

lemma high_corner (x : Weight) : ∃ i, dotPair (corner i) x = high x := by
  by_cases h₁ : max x.1 x.2 ≤ 0
  · exact ⟨0, by simp [dotPair, corner, high, max_eq_left h₁]⟩
  by_cases h₂ : x.2 ≤ x.1
  · exact ⟨1, by simp [dotPair, corner, high]; omega⟩
  · exact ⟨2, by simp [dotPair, corner, high]; omega⟩

lemma low_corner (x : Weight) : ∃ i, dotPair (corner i) x = low x := by
  by_cases h₁ : 0 ≤ min x.1 x.2
  · exact ⟨0, by simp [dotPair, corner, low, min_eq_left h₁]⟩
  by_cases h₂ : x.1 ≤ x.2
  · exact ⟨1, by simp [dotPair, corner, low]; omega⟩
  · exact ⟨2, by simp [dotPair, corner, low]; omega⟩

namespace Four

def total (x : Four) := x.a + x.b + x.c + x.d

def cost (x : Four) : ℤ :=
  high x.total - low x.a - low x.b - low x.c - low x.d

theorem piece_identity (x : Four) (i j k m n : Fin 3) :
    (piece i j k m n).pairing x =
      dotPair (corner i) x.total - dotPair (corner j) x.a -
        dotPair (corner k) x.b - dotPair (corner m) x.c - dotPair (corner n) x.d := by
  simp only [piece, pairing, dotPair, total, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
  ring

theorem cost_le_three (x : Four) (h : x.q = 1) : x.cost ≤ 3 := by
  obtain ⟨i,hi⟩ := high_corner x.total
  obtain ⟨j,hj⟩ := low_corner x.a
  obtain ⟨k,hk⟩ := low_corner x.b
  obtain ⟨m,hm⟩ := low_corner x.c
  obtain ⟨n,hn⟩ := low_corner x.d
  have hh := dual_bound x h i j k m n
  rwa [piece_identity, hi, hj, hk, hm, hn] at hh

theorem cost_le_two (x : Four) (h : x.q = 1) (hz : x.d = 0) : x.cost ≤ 2 := by
  obtain ⟨i,hi⟩ := high_corner x.total
  obtain ⟨j,hj⟩ := low_corner x.a
  obtain ⟨k,hk⟩ := low_corner x.b
  obtain ⟨m,hm⟩ := low_corner x.c
  have hh := dual_bound_three x h hz i j k m
  have hi0 : dotPair (corner i) x.d = low x.d := by simp [hz, dotPair, low]
  rwa [piece_identity, hi, hj, hk, hm, hi0] at hh

theorem sharp_costs :
    (∃ x : Four, x.d = 0 ∧ x.q = 1 ∧ x.cost = 2) ∧
      ∃ y : Four, y.q = 1 ∧ y.cost = 3 := by
  exact ⟨⟨⟨(1,1),(0,-1),0,0⟩, by decide⟩,
    ⟨⟨(1,0),(0,-1),(-1,0),(-1,0)⟩, by decide⟩⟩

end Four

end
end PhasePrices.Splitting
