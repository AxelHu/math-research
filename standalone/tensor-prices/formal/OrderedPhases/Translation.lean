module

public import OrderedPhases.Deep
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Algebra.FreeAbelianGroup.Finsupp
public import Mathlib.Data.ZMod.Basic

@[expose] public section

/-!
# The cyclic action on normalized free letters

We work with the explicit semidirect product. The transfer over all
translations of every normalized letter vanishes after abelianization.
It follows directly that a fixed vector is zero, since a free abelian
group has no torsion. This proof works also for composite moduli.
-/

namespace OrderedPhases.Translation

variable {D : Type*} [AddGroup D] [DecidableEq D]

abbrev Kernel (D : Type*) [AddGroup D] := FreeGroup (Letters (0 : D))

def twist (t : D) : Kernel D →* Kernel D :=
  FreeGroup.lift (fun s => (symbol 0 t)⁻¹ * symbol 0 (t + s.val))

theorem twist_symbol (t s : D) :
    twist t (symbol 0 s) = (symbol 0 t)⁻¹ * symbol 0 (t+s) := by
  by_cases h : s = 0
  · rw [h,show symbol 0 (0 : D) = 1 by simp [symbol],map_one,add_zero,inv_mul_cancel]
  rw [show symbol 0 s = FreeGroup.of ⟨s,h⟩ from dite_eq_right h]
  exact FreeGroup.lift_apply_of

theorem twist_zero (x : Kernel D) : twist 0 x = x := by
  have h : twist (0 : D) = MonoidHom.id _ := by
    apply FreeGroup.ext_hom
    intro s
    simp [twist,symbol,s.property]
  rw [h]
  rfl

theorem twist_add (t u : D) (x : Kernel D) : twist (t+u) x = twist t (twist u x) := by
  have h : twist (t+u) = (twist t).comp (twist u) := by
    apply FreeGroup.ext_hom
    intro s
    rw [show FreeGroup.of s = symbol 0 s.val by simp [symbol,s.property],
      MonoidHom.comp_apply,twist_symbol,twist_symbol,map_mul,map_inv,
      twist_symbol,twist_symbol,add_assoc]
    group
  exact DFunLike.congr_fun h x

def action : Multiplicative D →* MulAut (Kernel D) where
  toFun t :=
    { toFun := twist t.toAdd
      invFun := twist (-t.toAdd)
      left_inv := by intro x; rw [← twist_add,neg_add_cancel,twist_zero]
      right_inv := by intro x; rw [← twist_add,add_neg_cancel,twist_zero]
      map_mul' := map_mul _ }
  map_one' := MulEquiv.ext fun x => twist_zero x
  map_mul' t u := MulEquiv.ext fun x => twist_add t.toAdd u.toAdd x

def coeff (x : Kernel D) : Additive (Group.Abelianization (Kernel D)) :=
  Additive.ofMul (Group.Abelianization.of x)

omit [DecidableEq D] in
theorem coeff_mul (x y : Kernel D) : coeff (x*y) = coeff x + coeff y := by
  simp [coeff]

omit [DecidableEq D] in
theorem coeff_inv (x : Kernel D) : coeff x⁻¹ = -coeff x := by
  simp [coeff]

theorem transfer [Fintype D] (x : Kernel D) : ∑ t : D, coeff (twist t x) = 0 := by
  induction x using FreeGroup.induction_on with
  | one =>
    have h : coeff (1 : Kernel D) = 0 := by rw [coeff,map_one]; rfl
    simp [h]
  | of s =>
    rw [show FreeGroup.of s = symbol 0 s.val by simp [symbol,s.property]]
    simp only [twist_symbol,coeff_mul,coeff_inv,Finset.sum_add_distrib,Finset.sum_neg_distrib]
    have h := Equiv.sum_comp (Equiv.addRight s.val) (fun t => coeff (symbol 0 t))
    change ∑ t : D, coeff (symbol 0 (t+s.val)) = _ at h
    rw [h,neg_add_cancel]
  | inv_of s ih => simp only [map_inv,coeff_inv,Finset.sum_neg_distrib,ih,neg_zero]
  | mul x y hx hy => simp only [map_mul,coeff_mul,Finset.sum_add_distrib,hx,hy,add_zero]

variable {p : ℕ} [NeZero p]

theorem fixed {x : Kernel (ZMod p)}
    (h : Group.Abelianization.of (twist 1 x) = Group.Abelianization.of x) :
    x ∈ commutator (Kernel (ZMod p)) := by
  have he (n : ℕ) : Group.Abelianization.of (twist (n : ZMod p) x) = Group.Abelianization.of x := by
    induction n with
    | zero => rw [Nat.cast_zero,twist_zero]
    | succ n ih =>
      rw [Nat.cast_succ,twist_add]
      have ht := congrArg (Group.Abelianization.lift
        (Group.Abelianization.of.comp (twist (n : ZMod p)))) h
      simpa using ht.trans (by simpa using ih)
  have hf (t : ZMod p) : coeff (twist t x) = coeff x := by
    have ht := he t.val
    rw [ZMod.natCast_zmod_val] at ht
    rw [coeff,coeff,ht]
  have hz := transfer x
  simp only [hf,Finset.sum_const,Finset.card_univ,ZMod.card] at hz
  let e := FreeAddCommGroup.freeAddCommGroupEquivAdditive.symm.trans
    (FreeAddCommGroup.equivFinsupp (Letters (0 : ZMod p)))
  change p • (show Additive (FreeCommGroup (Letters (0 : ZMod p))) from coeff x) = 0 at hz
  have hzero := congrArg e hz
  rw [map_nsmul,map_zero,nsmul_eq_zero_iff_right (NeZero.ne p)] at hzero
  have hc : coeff x = 0 := e.injective (hzero.trans (map_zero e).symm)
  rw [← Group.Abelianization.ker_of,MonoidHom.mem_ker]
  exact Additive.ofMul.injective hc

end OrderedPhases.Translation
