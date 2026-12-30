module
public import PriceImaginary.Detect
public import PriceImaginary.Relabel
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.Tactic.Ring

/-!
# Exact first observation on full affine lists

The proof works over any finite field of size q with q+1 = 2sk,
k ≥ 3, except for the small case (s,k) = (1,3). It works for
every prescribed nonsquare. The auxiliary quadratic extension and
the permutations disappear from the hypotheses.
-/

@[expose] public section

namespace PhasePrices.Imaginary.Affine

open Complex Polynomial
open scoped Roots

variable {K : Type*} [Field K] [Fintype K] {D : K} {s k : ℕ}

/-- First observation of the hit phase and its conjugate, in the
unnormalized convention. Both permutations may vary independently
below k. At order k the same test works for every positive power. -/
def AtOrder (D : K) (s k : ℕ) : Prop :=
  ∃ π : K → Equiv.Perm (Fin k), ∀ n : ℕ, 0 < n →
    (∀ h : ℕ, h < k → ∀ σ τ : K → Equiv.Perm (Fin h),
      moment (letters readout) σ τ (lineHit (line D s)) I ^ n =
      moment (letters readout) σ τ (lineHit (line D s)) (-I) ^ n) ∧
    moment (letters readout) π π (lineHit (line D s)) I ^ n ≠
      moment (letters readout) π π (lineHit (line D s)) (-I) ^ n

theorem Data.atOrder {E : Type*} [Field E] [Algebra K E] [Fintype E]
    (d : Data K E D s k) : AtOrder D s k := by
  classical
  let e : Roots.GroupOf E k ≃ Fin k := Fintype.equivFinOfCardEq d.card_H
  refine ⟨rename e d.permutation, fun n hn => ?_⟩
  rw [moment_rename, moment_rename]
  have hbound : Fintype.card (Roots.GroupOf E k) * (2*s) = Fintype.card K + 1 := by
    rw [d.card_H, d.size]
    ring
  have hs := d.s_pos
  have hk := d.rows
  have hc := d.card_H
  have hpos : 0 < Fintype.card K := Fintype.card_pos
  have hshort : (Fintype.card (Roots.GroupOf E k)-1) * (2*s) < Fintype.card K := by
    rw [Nat.sub_mul, hbound, one_mul]
    omega
  have hkp : 2 * Fintype.card (Roots.GroupOf E k) ≤ Fintype.card K + 1 := by
    rw [hc, d.size]
    exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hs)
  have hv : Fintype.card K ^ 3 ≤ Fintype.card (Alphabet K s) := by
    rw [card_alphabet]
    exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
  have hinf : ∀ x y, Paired readout d.permutation x y → ∀ i, ∃ l,
      ((x i : Alphabet K s).val.coeff (2*s)) = ((y l).val.coeff (2*s)) := by
    intro x y h i
    exact ⟨i, d.recovered (fun z => (x z).val) (fun z => (y z).val)
      (fun z => bounded (x z)) (fun z => bounded (y z)) h i⟩
  have hfinal := first_observation (id : K → K) Function.injective_id
    (fun P : Alphabet K s => P.val) Subtype.val_injective bounded (fun _ _ => rfl)
    hbound.le hshort (fun _ => hinf) (line D s) (line_card D s)
    d.paired d.detect d.positive_outside d.negative_mem d.separated (by omega)
    hv (by omega) hkp hn
  exact ⟨fun h hh => hfinal.1 h (by omega), hfinal.2⟩

/-- The nonsquare is arbitrary and no auxiliary data are assumed. -/
theorem first_k (hD : ¬ IsSquare D) (hsize : Fintype.card K + 1 = 2*(s*k))
    (hk : 3 ≤ k) (h₅ : Fintype.card K ≠ 5) : AtOrder D s k := by
  classical
  have hgap : 2*s+1 < s*k := by
    by_cases hs : s ≤ 1
    · interval_cases s <;> simp_all
      omega
    · have := Nat.mul_le_mul_left s hk
      omega
  let P : K[X] := X ^ 2 - C D
  have hir : Irreducible P := irreducible_X_pow_sub_C_of_prime Nat.prime_two
    (fun x hx => hD ⟨x, by rw [← sq, hx]⟩)
  let : Fact (Irreducible P) := ⟨hir⟩
  let : Module.Finite K (AdjoinRoot P) := Module.Finite.of_basis
    (AdjoinRoot.powerBasis hir.ne_zero).basis
  let : Finite (AdjoinRoot P) := Module.finite_of_finite K
  let : Fintype (AdjoinRoot P) := Fintype.ofFinite _
  have hcard : Fintype.card (AdjoinRoot P) = Fintype.card K ^ 2 := by
    rw [Module.card_eq_pow_finrank (K := K), (AdjoinRoot.powerBasis hir.ne_zero).finrank,
      AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C]
  have hd : 2*(s*k) ∣ Fintype.card (AdjoinRoot P) - 1 := by
    rw [hcard, ← hsize]
    refine ⟨Fintype.card K - 1, ?_⟩
    have hq : 0 < Fintype.card K := Fintype.card_pos
    rw [Nat.mul_sub, mul_one, add_mul, one_mul, sq]
    omega
  obtain ⟨ζ,hζ⟩ := Roots.exists_primitive hd
  have he : AdjoinRoot.root P ^ 2 = algebraMap K (AdjoinRoot P) D := by
    have hz : aeval (AdjoinRoot.root P) P = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    exact sub_eq_zero.mp (by simpa [P] using hz)
  exact Data.atOrder (E := AdjoinRoot P)
    ⟨hsize,hgap,hk,hD,AdjoinRoot.root P,he,ζ,hζ⟩

end PhasePrices.Imaginary.Affine
