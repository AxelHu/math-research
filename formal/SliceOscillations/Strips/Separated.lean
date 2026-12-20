import SliceOscillations.Strips.Six

/-! Differences forced by excluding distances one and three. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Strips.Separated

open Set Function Filter Topology Metric MeasureTheory Measure
open scoped NNReal ENNReal

open Pigeon

variable {S : Finset ℕ}

theorem two (s : Pigeon.Rows S) (m : 5 < S.card) (n₁ : ¬Gap S 1) : Gap S 2 := by
  by_contra n₂
  have step {i j : ℕ} (a : i ∈ S) (b : j ∈ S) (p : i < j) : i+3 ≤ j := by
    have u : j-i ≠ 1 := fun w => n₁ (w ▸ Thin.gap a b p)
    have v : j-i ≠ 2 := fun w => n₂ (w ▸ Thin.gap a b p)
    omega
  obtain ⟨i,a,j,b,k,c,l,d,r,e,t,f,u,v,w,x,y,z⟩ := Six.six s m
  have b₁ := step a b u
  have b₂ := step b c v
  have b₃ := step c d w
  have b₄ := step d e x
  have b₅ := step e f y
  omega

theorem larger (s : Pigeon.Rows S) (m : 5 < S.card) (n₁ : ¬Gap S 1) (n₃ : ¬Gap S 3) :
    Gap S 4 ∧ Gap S 10 := by
  have step {i j : ℕ} (a : i ∈ S) (b : j ∈ S) (p : i < j) :
      i+2 = j ∨ i+4 ≤ j := by
    have u : j-i ≠ 1 := fun w => n₁ (w ▸ Thin.gap a b p)
    have v : j-i ≠ 3 := fun w => n₃ (w ▸ Thin.gap a b p)
    omega
  obtain ⟨i,a,j,b,k,c,l,d,r,e,t,f,u,v,w,x,y,z⟩ := Six.six s m
  have b₁ := step a b u
  have b₂ := step b c v
  have b₃ := step c d w
  have b₄ := step d e x
  have b₅ := step e f y
  constructor
  · have h : i+4 = k ∨ k+4 = r := by omega
    rcases h with q|q
    · exact ⟨_,a,_,c,q⟩
    exact ⟨_,c,_,e,q⟩
  have h : i+10 = t ∨ i+10 = r ∨ j+10 = t := by omega
  rcases h with q|q|q
  · exact ⟨_,a,_,f,q⟩
  · exact ⟨_,a,_,e,q⟩
  exact ⟨_,b,_,f,q⟩

end SliceOscillations.Strips.Separated
