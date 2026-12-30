module

public import FourAnalysis.Height

@[expose] public section

/-!
# Correcting the identity into a finite-index subgroup

The output is an additive correction with small image. No splitting
of the original quotient or of the frequency graph is assumed.
-/

namespace FourAnalysis.Inversion

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

open scoped Classical
variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  [Fintype X] [Fintype Y] {m : ℕ}

omit [Fintype X] [Fintype Y] in
lemma lift_cyclic (π : X →+ Y) (he : ∀ x : X, m • x = 0)
    (H : AddSubgroup X)
    (hl : ∀ p i : ℕ, p.Prime → p^i ∣ m → ∀ x : X, p^i • x = 0 →
        ∃ y ∈ H, p^i • y = 0 ∧ π y = π x)
    {p e n : ℕ} (hp : p.Prime) (hn' : n = p^e) (f : ZMod n →+ X) :
    ∃ g : ZMod n →+ H, ∀ z, π (g z).val = π (f z) := by
  have hn : addOrderOf (f 1) ∣ n := by
    rw [addOrderOf_dvd_iff_nsmul_eq_zero, ← map_nsmul, nsmul_eq_mul, ZMod.natCast_self,
      zero_mul, map_zero]
  obtain ⟨i,-,hi⟩ := (Nat.dvd_prime_pow hp).mp (hn.trans hn'.dvd)
  have hdiv : p^i ∣ m := by rw [← hi]; exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr (he _)
  obtain ⟨y,hy,ho,hπ⟩ := hl p i hp hdiv (f 1) (by rw [← hi]; exact addOrderOf_nsmul_eq_zero _)
  rw [← hi] at ho
  have hd : n • y = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp ((addOrderOf_dvd_iff_nsmul_eq_zero.mpr ho).trans hn)
  let g : {p : ℤ →+ H // p n = 0} := ⟨zmultiplesHom H ⟨y, hy⟩, by
    apply Subtype.ext
    rw [zmultiplesHom_apply, AddSubgroup.coe_zsmul, Nat.cast_smul_eq_nsmul]
    exact hd⟩
  refine ⟨ZMod.lift n g, ?_⟩
  intro z
  obtain ⟨a, rfl⟩ := ZMod.intCast_surjective z
  rw [ZMod.lift_coe]
  change π ((zmultiplesHom H ⟨y, hy⟩ a).val) = _
  rw [zmultiplesHom_apply, AddSubgroup.coe_zsmul, map_zsmul]
  change a • π y = π (f (a : ZMod n))
  rw [hπ, ← map_zsmul, ← map_zsmul, zsmul_eq_mul, mul_one]

theorem lift_quotient (π : X →+ Y) (hm : 0 < m) (he : ∀ x : X, m • x = 0) :
    ∃ (H : AddSubgroup X) (e : X →+ H),
      Nat.card H ≤ Nat.card Y ^ depth m ∧ ∀ x, π (e x).val = π x := by
  obtain ⟨H, hc, hl⟩ := height_lifts π (height_depth hm) hm
  obtain ⟨I, _, p, hp, k, ⟨E⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite X
  let n := fun i : I => p i ^ k i
  let A := fun i : I => ZMod (n i)
  let f := fun i => E.symm.toAddMonoidHom.comp (DirectSum.of A i)
  choose g hg using fun i => lift_cyclic π he H hl (hp i) (e := k i) rfl (f i)
  let G := DirectSum.toAddMonoid g
  refine ⟨H, G.comp E.toAddMonoidHom, hc, ?_⟩
  intro x
  have heq (z : DirectSum I A) : π (G z).val = π (E.symm z) := by
    induction z using DirectSum.induction_on with
    | zero => simp
    | of i y =>
      rw [show G (DirectSum.of A i y) = g i y from DirectSum.toAddMonoid_of g i y]
      exact hg i y
    | add x y hx hy =>
      rw [map_add, AddSubgroup.coe_add, map_add, map_add E.symm, map_add, hx, hy]
  simpa using heq (E x)

/-- X is the sum of a map into D and an error whose target has
polynomially bounded size. -/
theorem correction (D : AddSubgroup X) (hm : 0 < m) (he : ∀ x : X, m • x = 0) :
    ∃ (C : AddSubgroup X) (e : X →+ C) (p : X →+ D),
      Nat.card C ≤ D.index ^ depth m ∧ ∀ x, (p x).val + (e x).val = x := by
  obtain ⟨C, e, hc, hl⟩ := lift_quotient (QuotientAddGroup.mk' D) hm he
  let a := AddMonoidHom.id X - C.subtype.comp e
  have ha (x : X) : a x ∈ D := by
    rw [← QuotientAddGroup.eq_zero_iff]
    change QuotientAddGroup.mk' D (x - (e x).val) = 0
    rw [map_sub, hl, sub_self]
  refine ⟨C, e, a.codRestrict D ha, ?_, fun x => sub_add_cancel _ _⟩
  rwa [AddSubgroup.index_eq_card]

end
end FourAnalysis.Inversion
