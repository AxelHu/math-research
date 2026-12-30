module

public import PriceWeyr.Tests
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Minpoly.Finite

/-!
# Distinct binary labels in every degree at least three

The generator of the multiplicative group of the binary field and its
inverse have distinct minimal polynomials. Indeed the Frobenius orbit
already fills the root set, and none of the powers 2^j with j < n can
be congruent to -1 modulo 2^n - 1 when n ≥ 3.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Weyr.Binary

open Polynomial

variable {n : ℕ}

private theorem gap (hn : 3 ≤ n) (i : Fin n) : 2^i.val + 1 < 2^n - 1 := by
  have h1 : 2^i.val ≤ 2^(n-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2^2 ≤ 2^(n-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 2^n = 2^(n-1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  omega

private theorem orbit (hn : 3 ≤ n) (g : (GaloisField 2 n)ˣ)
    (hg : orderOf g = 2^n - 1) :
    (minpoly (ZMod 2) (g : GaloisField 2 n)).natDegree = n ∧
    ∀ x : GaloisField 2 n, aeval x (minpoly (ZMod 2) (g : GaloisField 2 n)) = 0 →
      ∃ i : Fin n, (g : GaloisField 2 n) ^ (2^i.val) = x := by
  let K := GaloisField 2 n
  let a : K := g
  let p := minpoly (ZMod 2) a
  have hne : p ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral a)
  have roots (i : Fin n) : a ^ (2^i.val) ∈ p.rootSet K := by
    rw [mem_rootSet_of_ne hne]
    have he := aeval_algHom_apply
      (FiniteField.frobeniusAlgHom (ZMod 2) K ^ i.val) a p
    rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, ZMod.card] at he
    refine he.trans ?_
    rw [show aeval a p = 0 from minpoly.aeval _ _]
    exact zero_pow (by positivity)
  let f (i : Fin n) : p.rootSet K := ⟨_,roots i⟩
  have small (i : Fin n) : 2^i.val ∈ Set.Iio (orderOf a) := by
    rw [Set.mem_Iio, show orderOf a = orderOf g from orderOf_units, hg]
    exact lt_trans (Nat.lt_succ_self _) (gap hn i)
  have inj : Function.Injective f := by
    intro i j he
    apply Fin.ext
    apply Nat.pow_right_injective (show 1 < 2 by decide)
    exact pow_injOn_Iio_orderOf (small i) (small j) (congrArg Subtype.val he)
  have lower := Nat.card_le_card_of_injective f inj
  have upper : p.natDegree ≤ n :=
    (minpoly.natDegree_le a).trans_eq (GaloisField.finrank 2 (by omega))
  have cnt : Nat.card (p.rootSet K) ≤ p.natDegree := p.ncard_rootSet_le K
  have bij := inj.bijective_of_nat_card_le ((cnt.trans upper).trans_eq (Nat.card_fin n).symm)
  refine ⟨upper.antisymm ((Nat.card_fin n).symm.le.trans (lower.trans cnt)), ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := bij.surjective ⟨x, (mem_rootSet_of_ne hne).mpr hx⟩
  exact ⟨i, congrArg Subtype.val hi⟩

/-- Monic irreducible binary polynomials other than the two linear ones. -/
def Label := {q : (ZMod 2)[X] // q.Monic ∧ Irreducible q ∧ 2 ≤ q.natDegree}

/-- Degree of an allowed primary label. -/
def deg (q : Label) : ℕ := q.val.natDegree

theorem positive (q : Label) : 0 < deg q := lt_of_lt_of_le (by decide) q.property.2.2

theorem two (hn : 3 ≤ n) : ∃ q q' : Label, q ≠ q' ∧ deg q = n ∧ deg q' = n := by
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (GaloisField 2 n)ˣ)
  rw [Nat.card_units, GaloisField.card _ _ (by omega)] at hg
  obtain ⟨hd,roots⟩ := orbit hn g hg
  have hd' := (orbit hn g⁻¹ (by rw [orderOf_inv,hg])).1
  have hint (a : GaloisField 2 n) : IsIntegral (ZMod 2) a := Algebra.IsIntegral.isIntegral a
  refine ⟨⟨_, minpoly.monic (hint g), minpoly.irreducible (hint g), by omega⟩,
    ⟨_, minpoly.monic (hint (g⁻¹ : (GaloisField 2 n)ˣ)),
      minpoly.irreducible (hint (g⁻¹ : (GaloisField 2 n)ˣ)), by omega⟩,
    ?_, hd, hd'⟩
  intro he
  have he' : minpoly (ZMod 2) (g : GaloisField 2 n) =
      minpoly (ZMod 2) ((g⁻¹ : (GaloisField 2 n)ˣ) : GaloisField 2 n) :=
    congrArg Subtype.val he
  obtain ⟨i, hi⟩ := roots (g⁻¹ : (GaloisField 2 n)ˣ) (by rw [he', minpoly.aeval])
  have hp : g ^ (2^i.val + 1) = 1 := by
    rw [pow_succ, show g ^ (2^i.val) = g⁻¹ by exact Units.ext (by simpa using hi), inv_mul_cancel]
  have hdvd := orderOf_dvd_of_pow_eq_one hp
  rw [hg] at hdvd
  exact (gap hn i).not_ge (Nat.le_of_dvd (Nat.succ_pos _) hdvd)

theorem labels (k : ℕ) : ∃ q q' : Label, q ≠ q' ∧ deg q = Dyadic.deg k ∧ deg q' = Dyadic.deg k :=
  two (Dyadic.deg_mono.monotone (Nat.zero_le k))

end PhasePrices.Weyr.Binary
