import CutOverlaps.GroupGainInput

/-! An additive projection of the planar lattice that is lossless
on any prescribed finite collection of values. It is chosen after
fixing the finite problem, so no support-size bound is needed. -/

open Set
namespace CutOverlaps.PlaneGain

def radix (N : ℤ) : ℤ × ℤ →+ ℤ where
  toFun x := x.1 + N * x.2
  map_zero' := by simp
  map_add' x y := by simp only [Prod.fst_add,Prod.snd_add]; ring

theorem embed_set {s : Set (ℤ × ℤ)} (hs : s.Finite) :
    ∃ e : ℤ × ℤ →+ ℤ, Set.InjOn e s := by
  obtain ⟨b,upper⟩ := (hs.image (fun x => |x.1|)).bddAbove
  let N := 2 * |b| + 1
  have pos : 0 < N := by unfold N; positivity
  have bound {x : ℤ × ℤ} (hx : x ∈ s) : |x.1| ≤ |b| :=
    (show |x.1| ≤ b from upper (mem_image_of_mem _ hx)).trans (le_abs_self _)
  refine ⟨radix N,?_⟩
  intro x hx y hy eq
  change x.1 + N*x.2 = y.1 + N*y.2 at eq
  have bx := abs_le.mp (bound hx)
  have by' := abs_le.mp (bound hy)
  have less {i j : ℤ} (h : i < j) : N*i + N ≤ N*j := by
    simpa only [mul_add,mul_one] using mul_le_mul_of_nonneg_left
      (show i+1 ≤ j by omega) pos.le
  rcases lt_trichotomy x.2 y.2 with l | e | l
  · have h := less l
    have size : N = 2 * |b| + 1 := rfl
    omega
  · rw [e] at eq
    exact Prod.ext (add_right_cancel eq) e
  · have h := less l
    have size : N = 2 * |b| + 1 := rfl
    omega

theorem embed (s : Finset (ℤ × ℤ)) :
    ∃ e : ℤ × ℤ →+ ℤ, Set.InjOn e (s : Set (ℤ × ℤ)) :=
  embed_set s.finite_toSet

end CutOverlaps.PlaneGain
