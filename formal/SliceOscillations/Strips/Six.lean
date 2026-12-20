import SliceOscillations.Strips.Thin

/-! Forced differences among six of thirteen occupied rows. -/

noncomputable section
set_option maxHeartbeats 420000
set_option maxRecDepth 4096
namespace SliceOscillations.Strips.Six

open Set Function Filter Topology Metric MeasureTheory Measure
open scoped NNReal ENNReal

open Pigeon

variable {S : Finset ℕ}

theorem six (s : Rows S) (u : 5 < S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S, ∃ e ∈ S, ∃ g ∈ S,
      a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < g ∧ g < 13 := by
  let f := S.orderEmbOfFin (show S.card = S.card from rfl)
  have m (i : Fin S.card) : f i ∈ S := S.orderEmbOfFin_mem rfl i
  let a : Fin S.card := ⟨0,by omega⟩
  let b : Fin S.card := ⟨1,by omega⟩
  let c : Fin S.card := ⟨2,by omega⟩
  let d : Fin S.card := ⟨3,by omega⟩
  let e : Fin S.card := ⟨4,by omega⟩
  let g : Fin S.card := ⟨5,u⟩
  exact ⟨_,m a,_,m b,_,m c,_,m d,_,m e,_,m g,
    f.strictMono (show a < b from Nat.lt_succ_self _),
    f.strictMono (show b < c from Nat.lt_succ_self _),
    f.strictMono (show c < d from Nat.lt_succ_self _),
    f.strictMono (show d < e from Nat.lt_succ_self _),
    f.strictMono (show e < g from Nat.lt_succ_self _),s _ (m g)⟩

theorem near (s : Pigeon.Rows S) (m : 5 < S.card) :
    Gap S 2 ∨ Gap S 3 ∨ Gap S 4 := by
  by_contra! t
  obtain ⟨n₂,n₃,n₄⟩ := t
  have step {i j : ℕ} (a : i ∈ S) (b : j ∈ S) (p : i < j) :
      i + 1 = j ∨ i + 5 ≤ j := by
    have u : j-i ≠ 2 := fun w => n₂ (w ▸ Thin.gap a b p)
    have v : j-i ≠ 3 := fun w => n₃ (w ▸ Thin.gap a b p)
    have z : j-i ≠ 4 := fun w => n₄ (w ▸ Thin.gap a b p)
    omega
  have skip {i j k : ℕ} (a : i ∈ S) (b : j ∈ S) (c : k ∈ S) (p : i < j) (q : j < k) :
      i + 6 ≤ k := by
    have d := step a b p
    have e := step b c q
    have f := step a c (p.trans q)
    omega
  obtain ⟨i,a,j,b,k,c,l,d,r,e,t,f,u,v,w,x,y,z⟩ := six s m
  have b₁ := skip a b c u v
  have b₂ := skip c d e w x
  omega

theorem far (s : Pigeon.Rows S) (m : 5 < S.card) :
    Gap S 5 ∨ Gap S 6 ∨ Gap S 7 ∨ Gap S 8 := by
  by_contra! t
  obtain ⟨n₅,n₆,n₇,n₈⟩ := t
  have step {i j : ℕ} (a : i ∈ S) (b : j ∈ S) (p : i < j) :
      j ≤ i + 4 ∨ i + 9 ≤ j := by
    have u : j-i ≠ 5 := fun w => n₅ (w ▸ Thin.gap a b p)
    have v : j-i ≠ 6 := fun w => n₆ (w ▸ Thin.gap a b p)
    have w : j-i ≠ 7 := fun w => n₇ (w ▸ Thin.gap a b p)
    have z : j-i ≠ 8 := fun w => n₈ (w ▸ Thin.gap a b p)
    omega
  obtain ⟨i,a,j,b,k,c,l,d,r,e,t,f,u,v,w,x,y,z⟩ := six s m
  have b₁ := step a b u
  have b₂ := step b c v
  have b₃ := step c d w
  have b₄ := step d e x
  have b₅ := step e f y
  have b₆ := step a c (by omega)
  have b₇ := step a d (by omega)
  have b₈ := step a e (by omega)
  have b₉ := step a f (by omega)
  omega

end SliceOscillations.Strips.Six
