module

public import OrderedStrategy.ClosedForm
public import OrderedStrategy.Coefficients

@[expose] public section

/-!
# The target with the p-th-power lift

The target defined with the integer lift [r]^p differs from the
negative of the ordinary-carry target by explicit local terms. The
first is a function of r obtainable from one block by interpolation.
The second accounts for changing the choice of signed representatives.
-/

namespace OrderedPhases.Strategy

open Finset OrderedPhases.Defect

variable {p : ℕ} [Fact p.Prime]

def liftDifference (r : ZMod p) : ℤ := ((r.val : ℤ) - (r.val : ℤ)^p) / (p : ℤ)

theorem liftDifference_spec (r : ZMod p) :
    (p : ℤ)*liftDifference r = (r.val : ℤ) - (r.val : ℤ)^p := by
  apply Int.mul_ediv_cancel'
  rw [← CharP.intCast_eq_zero_iff (ZMod p) p]
  simp only [Int.cast_sub, Int.cast_pow, Int.cast_natCast, ZMod.natCast_zmod_val,
    ZMod.pow_card, sub_self]

def charge (f h : ZMod p) : ℤ := if h = 0 then 0 else f.val

def both (f h : ZMod p) : ℤ := if h = 0 ∨ f = 0 then 0 else 1

theorem charge_pair (f h : ZMod p) : charge f h + charge (-f) h = (p : ℤ)*both f h := by
  by_cases hh : h = 0
  · simp [charge, both, hh]
  by_cases hf : f = 0
  · simp [charge, both, hf]
  let : NeZero f := ⟨hf⟩
  simp only [charge, both, hh, hf, or_self, ite_false, mul_one,
    ZMod.val_neg_of_ne_zero, Int.natCast_sub f.val_lt.le]
  abel

variable {I : Type*} [Fintype I]

/-- The numerator uses integer representatives and an overall minus sign. -/
def powerNumerator (f g : I → ZMod p) : ℤ :=
  -((total f).val : ℤ)^p - ∑ j : I × ZMod p, charge (f j.1) (high f g j)

def powerPayoff (f g : I → ZMod p) : ZMod p :=
  ((powerNumerator f g / (p : ℤ) : ℤ) : ZMod p)

theorem power_identity (f g : I → ZMod p) :
    powerNumerator f g = (p : ℤ) *
      (liftDifference (total f) - (∑ j : I × ZMod p, both (f j.1) (high f g j)) -
       payoffInt f g) := by
  rw [mul_sub, mul_sub, liftDifference_spec, mul_sum, payoff_closed]
  simp only [← charge_pair, sum_add_distrib, powerNumerator, charge]
  abel

theorem power_dvd (f g : I → ZMod p) : (p : ℤ) ∣ powerNumerator f g :=
  ⟨_, power_identity f g⟩

variable [DecidableEq I]

/-- A correction available to a single party. Only the distinguished
block k is used to recover the lift difference. -/
def correction (k : I) (j : I × ZMod p) (f h : ZMod p) : ZMod p :=
  (if j.1 = k then lookup (fun _ r => liftDifference r) j.2 f h else 0) - both f h

theorem power_local_change (k : I) (f g : I → ZMod p) :
    powerPayoff f g = (∑ j, correction k j (f j.1) (high f g j)) - payoff f g := by
  have hp : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [powerPayoff, power_identity, Int.mul_ediv_cancel_left _ hp]
  simp only [Int.cast_sub, Int.cast_sum, correction, sum_sub_distrib, payoff]
  congr 2
  rw [Fintype.sum_prod_type, sum_eq_single_of_mem k (mem_univ _)]
  · simp only [ite_true, high, sum_lookup]
  intro i _ hi
  simp only [ite_eq_right hi, sum_const_zero]

variable [Nonempty I] {X D : Type*} {L : I × ZMod p → X → D} {f g : X → I → ZMod p}

theorem Visible.power_sum_local (h : Visible L f g) :
    Local L (fun x => powerPayoff (f x) (g x) + payoff (f x) (g x)) := by
  obtain ⟨k⟩ := ‹Nonempty I›
  obtain ⟨u,v,hv⟩ := h
  refine ⟨fun j y => correction k j (u j y) (v j y), fun x => ?_⟩
  simp only [power_local_change k, sub_add_cancel]
  refine sum_congr rfl fun j _ => ?_
  have hu : u j (L j x) = f x j.1 := congrFun (hv x).1 j
  have hw : v j (L j x) = high (f x) (g x) j := congrFun (hv x).2 j
  simp only [hu,hw]

theorem Visible.power_on_relations [Fintype X] [Fintype D] [DecidableEq D]
    (h : Visible L f g) {n : X → ℤ} (hn : n ∈ relations L) :
    eval (fun x => powerPayoff (f x) (g x)) n =
      -eval (fun x => payoff (f x) (g x)) n := by
  have hz := local_vanishes h.power_sum_local hn
  rw [eq_neg_iff_add_eq_zero]
  simpa only [eval_apply, smul_add, sum_add_distrib] using hz

variable {Y : Type} [CommGroup Y] [Fintype Y] [DecidableEq Y] (v : Digits p Y)

theorem power_witness :
    eval (fun x => powerPayoff (rowLow v x) (rowHigh v x)) v.witness = -1 := by
  have h := (readout_visible (I := Fin 3) v id Function.injective_id).power_on_relations
    (n := v.witness) (v.witness_balanced id)
  exact h.trans (congrArg Neg.neg (eval_witness v))

theorem power_paddedWitness {J : Type} [Fintype J] [DecidableEq J] (e : Fin 3 ↪ J) :
    eval (fun x => powerPayoff (rowLow v x) (rowHigh v x)) (paddedWitness v e) = -1 := by
  let : Nonempty J := ⟨e 0⟩
  have h := (readout_visible (I := J) v id Function.injective_id).power_on_relations
    (padded_balanced v e id)
  exact h.trans (congrArg Neg.neg (eval_paddedWitness v e))

/-- A local change of answers followed by negation preserves locality
after applying any homomorphism of the answer group. -/
theorem Visible.power_local_iff {A : Type*} [AddCommGroup A] (χ : ZMod p →+ A)
    (h : Visible L f g) :
    Local L (fun x => χ (powerPayoff (f x) (g x))) ↔
    Local L (fun x => χ (payoff (f x) (g x))) := by
  obtain ⟨c,hc⟩ := h.power_sum_local
  have he (x : X) : χ (powerPayoff (f x) (g x)) + χ (payoff (f x) (g x)) =
      ∑ j, χ (c j (L j x)) := by
    rw [← map_add, ← map_sum]
    exact congrArg χ (hc x)
  constructor
  · rintro ⟨a,ha⟩
    refine ⟨fun j y => χ (c j y) - a j y, fun x => ?_⟩
    simp only [sum_sub_distrib, ← he, ← ha, add_sub_cancel_left]
  rintro ⟨a,ha⟩
  refine ⟨fun j y => χ (c j y) - a j y, fun x => ?_⟩
  simp only [sum_sub_distrib, ← he, ← ha, add_sub_cancel_right]

/-- Exact locality criterion for the original p-th-power target on the full cube. -/
theorem power_criterion {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
    {A : Type*} [AddCommGroup A] (χ : ZMod p →+ A) :
    Local (fun (j : J × ZMod p) x => readout v j x)
      (fun x => χ (powerPayoff (rowLow v x) (rowHigh v x))) ↔
    Fintype.card J = 1 ∨ (Fintype.card J = 2 ∧ ∃ b : A, p • b = χ 1) ∨ χ = 0 := by
  have hv := readout_visible (I := J) v id Function.injective_id
  apply Iff.trans (hv.power_local_iff χ)
  change Local (fun (j : J × ZMod p) x => readout v j x) (χ ∘ target v) ↔ _
  have hp := Fintype.card_pos (α := J)
  by_cases h1 : Fintype.card J = 1
  · exact iff_of_true (local_singleton v h1.le _) (.inl h1)
  by_cases h2 : Fintype.card J = 2
  · rw [local_two_iff v χ h2]
    refine ⟨fun h => .inr (.inl ⟨h2,h⟩), ?_⟩
    rintro (h|⟨_,h⟩|h)
    · exact (h1 h).elim
    · exact h
    · exact ⟨0, by rw [h, smul_zero, AddMonoidHom.zero_apply]⟩
  rw [local_many_iff v χ (by omega : 3 ≤ Fintype.card J)]
  simp [h1,h2]

end OrderedPhases.Strategy
