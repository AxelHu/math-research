module
public import PriceImaginary.Roots
import Mathlib.Tactic.Ring

/-!
# Exact first observation for every roots-of-unity family

For any finite field with 2k dividing its multiplicative group order
and k at least three, the mark is the line of multiples of T. No
permutations or algebraic witness data are assumed in the main result.
-/

@[expose] public section

namespace PhasePrices.Imaginary.Roots

open Polynomial Complex

variable {K : Type*} [Field K] {k : ℕ}

abbrev Word (K : Type*) := K × K × K

noncomputable def poly (p : Word K) : K[X] :=
  C p.1 + C p.2.1 * X + C p.2.2 * X ^ 2

theorem poly_injective : Function.Injective (poly (K := K)) := by
  intro p q h
  have a := congrArg (fun x : K[X] => x.coeff 0) h
  have b := congrArg (fun x : K[X] => x.coeff 1) h
  have c := congrArg (fun x : K[X] => x.coeff 2) h
  simp [poly, coeff_C_mul, coeff_C, coeff_X_pow] at a b c
  exact Prod.ext a (Prod.ext b c)

theorem poly_degree (p : Word K) : (poly p).natDegree ≤ 2 := by
  unfold poly
  apply (natDegree_add_le ..).trans
  apply max_le
  · apply (natDegree_add_le ..).trans
    refine max_le (by simp) ((natDegree_C_mul_le p.2.1 X).trans ?_)
    rw [natDegree_X]
    exact Nat.le_succ 1
  · exact (natDegree_C_mul_le p.2.2 (X ^ 2)).trans_eq (natDegree_X_pow 2)

/-- The coefficient tested by the auxiliary quadratic discrepancy. -/
def coeffOne : Word K →ₗ[K] K where
  toFun p := p.2.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def evaluations (t : GroupOf K k) : Word K →ₗ[K] K where
  toFun p := p.1 + p.2.1 * val t + p.2.2 * val t ^ 2
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

/-- The marked multiples of T. -/
def line (K : Type*) [Field K] : Submodule K (Word K) where
  carrier := {p | p.1 = 0 ∧ p.2.2 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    exact ⟨by simp [ha, hb], by simp [ha', hb']⟩
  smul_mem' := by
    rintro c a ⟨ha, ha'⟩
    exact ⟨by simp [ha], by simp [ha']⟩

theorem line_card [Fintype K] : Nat.card (line K) = Fintype.card K := by
  let e : line K ≃ K :=
    { toFun := fun p => p.val.2.1
      invFun := fun a => ⟨(0,a,0), rfl, rfl⟩
      left_inv := fun p => Subtype.ext
        (Prod.ext p.property.1.symm (Prod.ext rfl p.property.2.symm))
      right_inv := fun _ => rfl }
  exact (Nat.card_congr e).trans Nat.card_eq_fintype_card

def positive (r : K) (z : GroupOf K k) : Word K := (r / val z, 0, val z)
def negative (r : K) (z : GroupOf K k) : Word K := (0, val z + r / val z, 0)

variable [Fintype K] [DecidableEq K]

theorem paired {r : K} (hr : IsPrimitiveRoot r (2*k)) (hk : 0 < k) :
    Paired evaluations (matching hr hk) (positive r) (negative r) := by
  intro t z
  simpa only [evaluations, LinearMap.coe_mk, AddHom.coe_mk, positive, negative,
    zero_mul, add_zero, zero_add] using matching_identity hr hk t z

omit [DecidableEq K] in
theorem detect {r : K} (hr : IsPrimitiveRoot r (2*k)) (hk : 3 ≤ k) :
    squares coeffOne (positive (k := k) r) ≠ squares coeffOne (negative (k := k) r) := by
  have hn := nonzero_squares hr hk
  simpa [squares, positive, negative, coeffOne] using Ne.symm hn

/-- For the stated family the exact canonical test already works for
every power. The tensor alphabet and the phase do not involve r. -/
theorem first_k (hk : 3 ≤ k) (hd : 2*k ∣ Fintype.card K - 1) :
    ∃ π : GroupOf K (2*k) → Equiv.Perm (GroupOf K k), ∀ n : ℕ, 0 < n →
      (∀ h : ℕ, h < k → ∀ σ τ : GroupOf K (2*k) → Equiv.Perm (Fin h),
        moment (letters evaluations) σ τ (lineHit (line K)) I ^ n =
        moment (letters evaluations) σ τ (lineHit (line K)) (-I) ^ n) ∧
      moment (letters evaluations) π π (lineHit (line K)) I ^ n ≠
        moment (letters evaluations) π π (lineHit (line K)) (-I) ^ n := by
  obtain ⟨r,hr⟩ := exists_primitive hd
  let : NeZero k := ⟨by omega⟩
  let : NeZero (2*k) := ⟨by omega⟩
  have hkr : IsPrimitiveRoot (r ^ 2) k := hr.pow (by omega) rfl
  have hrow : Fintype.card (GroupOf K k) = k :=
    Nat.card_eq_fintype_card.symm.trans hkr.card_rootsOfUnity
  have hcol : Fintype.card (GroupOf K (2*k)) = 2*k :=
    Nat.card_eq_fintype_card.symm.trans hr.card_rootsOfUnity
  have hc := Nat.le_of_dvd (Nat.sub_pos_of_lt (Fintype.one_lt_card (α := K))) hd
  have hv : Fintype.card K ^ 3 ≤ Fintype.card (Word K) := by
    simp only [Word, Fintype.card_prod]
    exact le_of_eq (by ring)
  have h₀ : 0 < k := by omega
  refine ⟨matching hr h₀, fun n hn => ?_⟩
  have hF (i : GroupOf K k) : positive r i ∉ line K := fun h => val_ne i h.2
  have hG (i : GroupOf K k) : negative r i ∈ line K := ⟨rfl, rfl⟩
  have hs (i j : GroupOf K k) (hne : i ≠ j) : positive r i - positive r j ∉ line K :=
    fun h => hne (val_injective (sub_eq_zero.mp h.2))
  have hev (t : GroupOf K (2*k)) (p : Word K) :
      evaluations t p = (poly p).eval (val t) := by simp [evaluations, poly]
  have hshort : (Fintype.card (GroupOf K k)-1) * 2 < Fintype.card (GroupOf K (2*k)) := by
    rw [hrow, hcol]
    omega
  have hbound : Fintype.card (GroupOf K k) * 2 = Fintype.card (GroupOf K (2*k)) := by
    rw [hrow, hcol, mul_comm]
  have hfinal := first_observation val val_injective poly poly_injective poly_degree hev
    (hbound.le.trans (Nat.le_succ _)) hshort (fun h => (h.ne hbound.symm).elim)
    (line K) line_card (paired hr h₀) (detect hr hk) hF hG hs
    (by omega) hv (by omega) (by omega) hn
  exact ⟨fun h hh => hfinal.1 h (by omega), hfinal.2⟩

end PhasePrices.Imaginary.Roots
