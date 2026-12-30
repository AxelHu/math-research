module
public import CommutingLifts.MarkedLayersFrobenius

/-!
# Two nonisomorphic complements of order 147
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace MarkedLayers

open Finset
open scoped Classical

namespace Small

open SemidirectProduct
abbrev C := Multiplicative (ZMod 3)
abbrev Y := Multiplicative (ZMod 7)
abbrev A := Y × Y
def gen : C := Multiplicative.ofAdd 1

def act (i : C) (x : Y) := x ^ (2 ^ i.toAdd.val)

set_option maxHeartbeats 600000 in
theorem compose_act : ∀ i j x, act (i*j) x = act i (act j x) := by decide +kernel

theorem trivial (x : Y) : act 1 x = x := pow_one x

theorem noFix : ∀ i : C, i ≠ 1 → ∀ x, act i x = x → x = 1 := by decide +kernel

def single (i : C) : MulAut Y where
  toFun := act i
  invFun := act i⁻¹
  left_inv x := by simp only [← compose_act, inv_mul_cancel, trivial]
  right_inv x := by simp only [← compose_act, mul_inv_cancel, trivial]
  map_mul' x y := mul_pow x y _

def sign (b : Bool) (i : C) := if b then i⁻¹ else i

theorem sign_mul (b : Bool) (i j : C) : sign b (i*j) = sign b i * sign b j := by
  cases b <;> simp [sign, mul_comm]

def action (b : Bool) : C →* MulAut A :=
  MonoidHom.mk' (fun i => (single i).prodCongr (single (sign b i))) (by
    intro i j
    apply MulEquiv.ext
    intro x
    apply Prod.ext
    · exact compose_act _ _ _
    change act (sign b (i*j)) x.2 = act (sign b i) (act (sign b j) x.2)
    rw [sign_mul, compose_act])

abbrev E (b : Bool) := A ⋊[action b] C

theorem free (b : Bool) : Frobenius.free (action b) := by
  intro i hi x hx
  have hs : sign b i ≠ 1 := by cases b <;> simp [sign, hi]
  exact Prod.ext (noFix i hi x.1 (congrArg Prod.fst hx))
    (noFix _ hs x.2 (congrArg Prod.snd hx))

theorem seven : ∀ x : Y, x ^ 7 = 1 := by decide +kernel
theorem not_seven : ∀ i : C, i ^ 7 = 1 → i = 1 := by decide +kernel

theorem test {b : Bool} (g : E b) (x : A) :
    g * inl x = inl x ^ 2 * g ↔ action b g.right x = x ^ 2 := by
  rw [← map_pow]
  constructor
  · intro h
    have hm := congrArg SemidirectProduct.left h
    simp only [mul_left, right_inl, left_inl, map_one, MulAut.one_apply] at hm
    rwa [mul_comm _ g.left, mul_right_inj] at hm
  intro h
  apply SemidirectProduct.ext
  · simp only [mul_left, right_inl, left_inl, map_one, MulAut.one_apply, h, mul_comm]
  · simp only [mul_right, right_inl, mul_one, one_mul]

/-- A group-theoretic property, without a distinguished kernel or quotient. -/
def doubles {G : Type*} [Group G] (g : G) : Prop :=
  ∀ x : G, x ^ 7 = 1 → g * x = x ^ 2 * g

theorem positive : doubles (inr gen : E false) := by
  rintro ⟨x,i⟩ h
  have hi : i = 1 := by
    apply not_seven
    have ht := congrArg rightHom h
    rw [map_pow, map_one] at ht
    exact ht
  subst i
  change (inr gen : E false) * inl x = inl x ^ 2 * inr gen
  exact (test _ _).mpr rfl

theorem incompatible : ∀ i : C,
    ¬(act i (Multiplicative.ofAdd 1) = (Multiplicative.ofAdd 1 : Y) ^ 2 ∧
      act i⁻¹ (Multiplicative.ofAdd 1) = (Multiplicative.ofAdd 1 : Y) ^ 2) := by
  decide +kernel

theorem negative (g : E true) : ¬ doubles g := by
  intro h
  let a : Y := Multiplicative.ofAdd 1
  have all (x : A) : action true g.right x = x ^ 2 := by
    apply (test g x).mp
    apply h
    rw [← map_pow, show x ^ 7 = 1 from Prod.ext (seven _) (seven _), map_one]
  exact incompatible g.right ⟨congrArg Prod.fst (all (a,1)), congrArg Prod.snd (all (1,a))⟩

theorem nonisomorphic : IsEmpty (E false ≃* E true) := by
  constructor
  intro e
  apply negative (e (inr gen))
  intro x hx
  obtain ⟨y,rfl⟩ := e.surjective x
  have hy : y^7 = 1 := e.injective (by rwa [map_pow, map_one])
  simpa only [map_mul, map_pow] using congrArg e (positive y hy)

end Small

end MarkedLayers

end
end CommutingLifts
