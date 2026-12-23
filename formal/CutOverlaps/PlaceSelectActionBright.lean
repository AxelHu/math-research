import CutOverlaps.PlaceSelectActionAxis

noncomputable section
open Set Filter Matrix
open scoped Classical
namespace CutOverlaps.PlaceSelect

open scoped ComplexConjugate Pointwise
namespace Projective

open History History.Sets RealMultipliers Topology

variable {A : Type*} {Ω K : Set ℂ} {f : A → ℂ → ℂ} {F : OpenFamily Ω f}
    {x y : ℂ} {M N : Mat} {a b : Function.End Ω} {G : Finset Mat} {n : ℕ}

variable [Fintype A]

theorem Match.bright (q : Match G (letters F)) (ir : Irreducible G)
    (nr : ¬ AllReal Ω f) : Twist.Bright G := by
  unfold AllReal at nr
  push Not at nr
  obtain ⟨w,ne,x,hx,fix,ni⟩ := nr
  obtain ⟨M,m,one,⟨p⟩,d,u⟩ := q.axis w ne hx fix
  obtain ⟨B,hb,C,hc,b,c⟩ := q.point ir p one hx u
  refine Twist.bright_of_moves m hb hc p.u p.strong ?_ p.diagonal b c
  intro bad
  apply ni
  rw [← d,← p.slope,← inv_div p.a,Complex.inv_im,bad]
  simp

theorem Match.dense [Nonempty A] (q : Match G (letters F)) (ir : Irreducible G) :
    DensePair G := by
  let i : A := Classical.arbitrary A
  let w := [i]
  have ne : w ≠ [] := by simp [w]
  obtain ⟨x,hx,fix⟩ := (F.fixed_point w ne).1.exists
  obtain ⟨M,m,one,⟨p⟩,_,u⟩ := q.axis w ne hx fix
  obtain ⟨B,hb,C,hc,b,c⟩ := q.point ir p one hx u
  exact dense_of_moves m hb hc p.u p.strong p.diagonal b c

end Projective

end CutOverlaps.PlaceSelect
