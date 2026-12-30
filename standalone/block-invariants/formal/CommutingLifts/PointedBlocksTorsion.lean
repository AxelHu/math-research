module
public import Mathlib.RingTheory.Coprime.Lemmas
public import CommutingLifts.PointedBlocksProjection

/-!
# The point summand and the integral torsion bound
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace PointedBlocks

open Finset
open scoped Classical

namespace Augment

variable {R S T : Type*} [Ring R] [Ring S] [Ring T]

/-- A perfect pairing of columns with rows splits off the copies of the point. -/
theorem split {I : Type*} [Fintype I] [DecidableEq I] (P Q : I → R)
    (e : R) (he : ∀ i, P i * e = P i) (hd : ∀ i j, Q i * P j = if i = j then e else 0) :
    IsIdempotentElem (∑ i, P i * Q i) ∧
      (∀ x ∈ AddSubgroup.closure (Set.range P), (1 - ∑ i, P i * Q i) * x = 0) := by
  let w := ∑ i, P i * Q i
  have hw (j : I) : w * P j = P j := by
    simp [w, sum_mul, mul_assoc, hd, mul_ite, he]
  refine ⟨?_, ?_⟩
  · change w * (∑ i, P i * Q i) = ∑ i, P i * Q i
    simp only [mul_sum, ← mul_assoc, hw]
  · intro x hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      rw [sub_mul, one_mul, hw]
      exact sub_self _
    | zero => rw [mul_zero]
    | neg x hx hi => rw [mul_neg, hi, neg_zero]
    | add x y hx hy h₁ h₂ => rw [mul_add, h₁, h₂, zero_add]

/-- A scalar factorization through the point kills the complementary projector. -/
theorem factor {n : ℕ} {x r : R} {I : Type*} [Fintype I] (a b : I → R)
    (hx : n • x = ∑ i, a i * b i) (hr : r * x = r) (ha : ∀ i, r * a i = 0) :
    n • r = 0 := by
  calc
    _ = r * (n • x) := by rw [mul_smul_comm, hr]
    _ = 0 := by simp only [hx, mul_sum, ← mul_assoc, ha, zero_mul, sum_const_zero]

/-- When passing to a product no accumulation of denominators occurs. -/
theorem product (t : R →+ S →+ T) {e a : R} {f b : S} {m n l : ℕ}
    (ha : m • (e - a) = 0) (hb : n • (f - b) = 0) (hm : m ∣ l) (hn : n ∣ l) :
    l • (t e f - t a b) = 0 := by
  have ha' : l • (e - a) = 0 := by
    obtain ⟨d, hd⟩ := hm
    rw [hd, mul_nsmul, ha, smul_zero]
  have hb' : l • (f - b) = 0 := by
    obtain ⟨d, hd⟩ := hn
    rw [hd, mul_nsmul, hb, smul_zero]
  rw [← sub_add_sub_cancel (t e f) (t e b) (t a b), smul_add, ← map_sub,
    ← map_nsmul, hb', map_zero, zero_add]
  have h : (t (l • (e - a))) b = 0 := by rw [ha', map_zero]; rfl
  simpa only [map_nsmul, map_sub, AddMonoidHom.nsmul_apply, AddMonoidHom.sub_apply] using h

theorem coprime_kill {A : Type*} [AddCommGroup A] {x : A} {m n : ℕ}
    (hm : m • x = 0) (hn : n • x = 0) (hc : m.Coprime n) : x = 0 := by
  obtain ⟨a, b, hab⟩ := Nat.Coprime.isCoprime hc
  have h := congrArg (fun s : ℤ => s • x) hab
  simpa only [add_smul, mul_smul, natCast_zsmul, hm, hn, smul_zero, zero_add,
    one_smul] using h.symm

/-- Descend a sharper annihilator from a computation with local denominators. -/
theorem descend {A : Type*} [AddCommGroup A] {x : A} {p a n d : ℕ}
    (hp : p ^ a • x = 0) (hn : n • d • x = 0) (hc : n.Coprime p) : d • x = 0 :=
  coprime_kill hn (by rw [smul_comm, hp, smul_zero]) (hc.pow_right a)

/-- After clearing denominators of a local isomorphism, the same rescaling of one
of its arrows inverts both composites on the torsion summands. -/
theorem integral_pair {x y F G : R} {n d : ℕ} (hc : n.Coprime d)
    (hx : d • x = 0) (hy : d • y = 0)
    (hf : G * F = n • x) (hg : F * G = n • y) :
    ∃ a : ℤ, (a • G) * F = x ∧ F * (a • G) = y := by
  obtain ⟨a, b, hab⟩ := Nat.Coprime.isCoprime hc
  have h (z : R) (hz : d • z = 0) : a • n • z = z := by
    have ht := congrArg (fun s : ℤ => s • z) hab
    simpa only [add_smul, mul_smul, natCast_zsmul, hz, smul_zero, add_zero,
      one_smul] using ht
  exact ⟨a, by rw [smul_mul_assoc, hf, h x hx], by rw [mul_smul_comm, hg, h y hy]⟩

theorem combine {x y x' y' f g f' g' : R}
    (h : g * f = x) (k : f * g = y) (h' : g' * f' = x') (k' : f' * g' = y')
    (h₁ : g * f' = 0) (h₂ : g' * f = 0) (h₃ : f * g' = 0) (h₄ : f' * g = 0) :
    (g + g') * (f + f') = x + x' ∧ (f + f') * (g + g') = y + y' := by
  simp only [mul_add, add_mul, h, k, h', k', h₁, h₂, h₃, h₄, add_zero, zero_add, and_self]

end Augment

end PointedBlocks

end
end CommutingLifts
