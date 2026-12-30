module
public import PriceImaginary.Collision
public import PriceImaginary.Raw

/-!
# The first complex observation for a matched polynomial witness

The theorem takes one explicitly matched pair of short lists, with the
nonzero quadratic discrepancy and line-incidence conditions, and
derives the full solution space, exact oriented moment, separation on
every positive grouped power, and agreement on all smaller tests.
-/

@[expose] public section

namespace PhasePrices.Imaginary

open Finset Polynomial Complex
open scoped ComplexConjugate

variable {K H V J : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype H]
  {E : J → V →ₗ[K] K} {π : J → Equiv.Perm H}
  {T : V →ₗ[K] K} {F G : H → V}

omit [Fintype H] in
theorem Paired.translated (hp : Paired E π F G) (t : K) (v : V) :
    Compatible (letters E) π π (translated F G t v) := by
  intro j i
  simp only [letters, Imaginary.translated, map_add, map_smul, hp j i, and_self]

variable [Nonempty H]

/-- Exhaustive parametrization by a common translation and one scalar.
Only ordinary scalar readouts and vector-space hypotheses enter here. -/
noncomputable def parametrization (L : Submodule K V)
    (hE : Intersecting E) (hc : CollisionTest E π T)
    (hp : Paired E π F G) (hn : squares T F ≠ squares T G)
    (hF : ∀ i, F i ∉ L) (hG : ∀ i, G i ∈ L) :
    K × V ≃ {x // Compatible (letters E) π π x} := by
  let m (p : K × V) : {x // Compatible (letters E) π π x} :=
    ⟨translated F G p.1 p.2, Paired.translated hp p.1 p.2⟩
  apply Equiv.ofBijective m
  constructor
  · rintro ⟨t,v⟩ ⟨u,w⟩ he
    obtain ⟨i⟩ := ‹Nonempty H›
    have ha : v + t • F i = w + u • F i := congrArg (fun x => x.val.1 i) he
    have hb : v + t • G i = w + u • G i := congrArg (fun x => x.val.2 i) he
    have hx : F i - G i ≠ 0 := sub_ne_zero.mpr (fun e => hF i (e.symm ▸ hG i))
    have hs : (t - u) • (F i - G i) = 0 := by
      have hg := congrArg₂ (· - ·) ha hb
      rw [sub_smul, sub_eq_zero, smul_sub, smul_sub]
      simpa only [add_sub_add_left_eq_sub] using hg
    have ht := sub_eq_zero.mp ((smul_eq_zero.mp hs).resolve_right hx)
    subst u
    exact Prod.ext rfl (add_right_cancel ha)
  · rintro ⟨⟨x,y⟩, hx⟩
    have hxy : Paired E π x y := fun j i => (hx j i).1
    obtain ⟨t,v,he⟩ := rigid hE hc hp hn hxy
    exact ⟨(t,v), Subtype.ext he⟩

variable [Fintype K] [Fintype V]

/-- The formula preceding division by the unphased value. -/
theorem exact_moment (L : Submodule K V) (hL : Nat.card L = Fintype.card K)
    (hE : Intersecting E) (hc : CollisionTest E π T)
    (hp : Paired E π F G) (hn : squares T F ≠ squares T G)
    (hF : ∀ i, F i ∉ L) (hG : ∀ i, G i ∈ L)
    (hsep : ∀ i j, i ≠ j → F i - F j ∉ L) :
    moment (letters E) π π (lineHit L) I =
      raw (Fintype.card K) (Fintype.card V) (Fintype.card H) := by
  rw [moment_equiv _ _ _ _ _ (parametrization L hE hc hp hn hF hG)]
  change (∑ p : K × V, I ^ imbalance (lineHit L) (translated F G p.1 p.2)) = _
  rw [Fintype.sum_prod_type, sum_translated L F G hF hG hsep (fun a => I ^ a)]
  simp [raw, hL]

variable [Fintype J]

/-- Arbitrary smaller orders, a fixed separating test, and every grouped
power. The leading coefficient assumption disappears if e k ≤ |J|. -/
theorem first_observation {e : ℕ}
    (t : J → K) (ht : Function.Injective t)
    (P : V → K[X]) (hP : Function.Injective P) (hd : ∀ v, (P v).natDegree ≤ e)
    (hEval : ∀ j v, E j v = (P v).eval (t j))
    (hn : Fintype.card H * e ≤ Fintype.card J + 1)
    (hshort : (Fintype.card H - 1) * e < Fintype.card J)
    (hinf : Fintype.card J < Fintype.card H * e →
      ∀ x y, Paired E π x y → ∀ i, ∃ l, (P (x i)).coeff e = (P (y l)).coeff e)
    (L : Submodule K V) (hL : Nat.card L = Fintype.card K)
    (hp : Paired E π F G) (hneq : squares T F ≠ squares T G)
    (hF : ∀ i, F i ∉ L) (hG : ∀ i, G i ∈ L)
    (hsep : ∀ i j, i ≠ j → F i - F j ∉ L)
    (hsize : 5 ≤ Fintype.card K) (hV : Fintype.card K ^ 3 ≤ Fintype.card V)
    (hk : 3 ≤ Fintype.card H) (hkp : 2 * Fintype.card H ≤ Fintype.card K + 1)
    {n : ℕ} (hpos : 0 < n) :
    (∀ h : ℕ, h < Fintype.card H → ∀ σ τ : J → Equiv.Perm (Fin h),
      moment (letters E) σ τ (lineHit L) I ^ n =
      moment (letters E) σ τ (lineHit L) (-I) ^ n) ∧
    moment (letters E) π π (lineHit L) I ^ n ≠
      moment (letters E) π π (lineHit L) (-I) ^ n := by
  constructor
  · intro h hh σ τ
    have hm : Fintype.card (Fin h) * e < Fintype.card J := by
      rw [Fintype.card_fin]
      exact (Nat.mul_le_mul_right _ (by omega : h ≤ Fintype.card H - 1)).trans_lt hshort
    exact congrArg (fun z : ℂ => z ^ n) (moment_low t ht P hP hd (letters E)
      hEval hm σ τ (lineHit L) I (-I))
  · have hmeet : 2 * e < Fintype.card J :=
      (Nat.mul_le_mul_right _ (by omega : 2 ≤ Fintype.card H - 1)).trans_lt hshort
    have hE := evaluation_intersecting t ht P hP hd E hEval hmeet
    have hc := evaluation_collision t ht P hP hd E hEval hn hshort π hinf T
    rw [← conj_I, moment_conj, exact_moment L hL hE hc hp hneq hF hG hsep]
    exact raw_all_powers hsize hV hk hkp hpos

end PhasePrices.Imaginary
