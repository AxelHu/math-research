module

public import OrderedStrategy.Relations
public import OrderedPowers.Witness

@[expose] public section

/-!
# A realized target with a nonzero integral witness

The readout is a homomorphism for any number of blocks. The target
has value one on the previously constructed three-block witness.
-/

namespace OrderedPhases.Strategy

open Finset OrderedPhases.Defect

variable {p : ℕ} [Fact p.Prime] {I : Type*} [Fintype I]
    {Y D : Type} [CommGroup Y] (v : Digits p Y)

def rowLow (x : I → Y) := v.low ∘ x

def rowHigh (x : I → Y) := v.high ∘ x

def target (x : I → Y) := payoff (rowLow v x) (rowHigh v x)

theorem rowTotal_mul (x y : I → Y) :
    total (rowLow v (x*y)) = total (rowLow v x) + total (rowLow v y) := by
  simp only [total, rowLow, Function.comp_apply, Pi.mul_apply, v.low_mul, sum_add_distrib]

def readout (j : I × ZMod p) : (I → Y) →* Y where
  toFun x := x j.1 * v.shift (j.2 * total (rowLow v x))
  map_one' := by
    have ht : total (rowLow v (1 : I → Y)) = 0 := by
      have h := rowTotal_mul v (1 : I → Y) 1
      rw [one_mul] at h
      exact left_eq_add.mp h
    rw [ht, mul_zero, v.shift_zero, mul_one]
    rfl
  map_mul' x y := by
    rw [rowTotal_mul, mul_add, v.shift_add, Pi.mul_apply, mul_mul_mul_comm]

theorem readout_surjective (j : I × ZMod p) :
    Function.Surjective (readout v j) := by
  classical
  intro y
  let z := y * v.shift (-(j.2 * v.low y))
  let x := fun i => if i = j.1 then z else v.pair 0 0
  refine ⟨x, ?_⟩
  have ht : total (rowLow v x) = v.low y := by
    rw [total, sum_eq_single j.1]
    · simp [x, z, rowLow, v.low_shift]
    · intro i _ hi
      simp [x, rowLow, hi, v.low_pair]
    · simp
  change x j.1 * v.shift (j.2 * total (rowLow v x)) = y
  rw [ht]
  simp only [x, ite_true, z, mul_assoc, ← v.shift_add, neg_add_cancel, v.shift_zero, mul_one]

theorem readout_visible (e : Y → D) (he : Function.Injective e) :
    Visible (fun (j : I × ZMod p) x => e (readout v j x)) (rowLow v) (rowHigh v) := by
  refine ⟨fun _ y => v.low (Function.invFun e y),
    fun _ y => v.high (Function.invFun e y), fun x => ?_⟩
  constructor <;> funext j <;> dsimp only <;> rw [Function.leftInverse_invFun he]
  · exact v.low_shift _ _
  · exact v.high_shift _ _

theorem readout_realizes [Nonempty I] (e : Y → D) (he : Function.Injective e) :
    Realizes (fun (j : I × ZMod p) x => e (readout v j x)) (target v) :=
  (readout_visible v e he).realizes

variable [Fintype Y] [DecidableEq Y]

theorem eval_witness :
    eval (target v) v.witness = 1 := by
  have h := (readout_visible (I := Fin 3) v id Function.injective_id).payoff_on_relations
    (n := v.witness) (v.witness_balanced id)
  change eval (target v) v.witness =
    (((∑ x, v.witness x * ((v.total x).val : ℤ)) / (p : ℤ) : ℤ) : ZMod p) at h
  rw [h, v.witness_mass, Int.ediv_self (Int.natCast_ne_zero.mpr
    (Fact.out : p.Prime).ne_zero), Int.cast_one]

theorem target_nonlocal [Fintype D] [DecidableEq D] (e : Y → D) :
    ¬Local (fun j x => e (v.readout j x)) (target v) := by
  intro h
  have hz := local_vanishes h (v.witness_balanced e)
  rw [eval_witness] at hz
  exact one_ne_zero hz

end OrderedPhases.Strategy
