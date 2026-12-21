import CutOverlaps.EliminationShared

/-! Eliminate the third coordinate of two equations with
a shared parameter. The cost is linear in each degree. -/

noncomputable section
open MvPolynomial Set
namespace CutOverlaps.Elimination

variable {p q : Poly} {j : Fin 3} {w : ℂ → Fin 3 → ℂ} {U : Set ℂ} {d e : ℕ}

theorem project (hp : p ≠ 0) (hq : q ≠ 0) (shared : Shared p q j)
    (pd : 0 < d) (pe : 0 < e)
    (left : ∀ i, degreeOf i p ≤ d) (right : ∀ i, degreeOf i q ≤ e)
    (op : IsOpen U) (cont : ∀ i, ContinuousOn (fun z => w z i) U)
    (inj : InjOn (fun z => w z j) U)
    (first : ∀ z ∈ U, eval (w z) p = 0) (second : ∀ z ∈ U, eval (w z) q = 0) :
    ∃ u : Poly, u ≠ 0 ∧ u ∈ box (8*d*e) (8*d*e) 0 ∧ ∀ z ∈ U, eval (w z) u = 0 := by
  obtain ⟨a,b,h,prime,l,r⟩ := UniqueFactorizationMonoid.exists_reduced_factors p hp q
  have fact : h ∣ p := ⟨a,l.symm⟩
  have fact' : h ∣ q := ⟨b,r.symm⟩
  have single_var := shared h fact fact'
  have nonzero : h ≠ 0 := ne_zero_of_dvd_ne_zero hp fact
  have ad : a ∣ p := ⟨h,l.symm.trans (mul_comm _ _)⟩
  have bd : b ∣ q := ⟨h,r.symm.trans (mul_comm _ _)⟩
  have degA (i) := (below hp ad i).trans (left i)
  have degB (i) := (below hq bd i).trans (right i)
  have room : d+e ≤ 8*d*e := by
    linarith only [Nat.le_mul_of_pos_right d pe,Nat.le_mul_of_pos_left e pd]
  have wide : 6*d*e ≤ 8*d*e := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
  obtain ⟨u,ne,small,A,B,expr⟩ := kernel (ne_zero_of_dvd_ne_zero hp ad)
    (ne_zero_of_dvd_ne_zero hq bd) prime degA degB room wide
  refine ⟨u,ne,small,?_⟩
  apply remove nonzero single_var op cont inj
  intro z hz
  rw [expr,mul_add,←mul_assoc,←mul_assoc,l,r,map_add,map_mul,map_mul,
    first z hz,second z hz,zero_mul,zero_mul,add_zero]

end CutOverlaps.Elimination
