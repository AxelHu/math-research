module

public import OrderedStrategy.Witness

@[expose] public section

/-!
# The three-block witness inside an arbitrary larger cube

On every extra coordinate we place a zero low digit and copy the high
digit of coordinate 1. The displayed letter at an extra site is then
a function of a single original letter, even after the common shift.
This preserves balance as well as the full integer digit mass.
-/

namespace OrderedPhases.Strategy

open Finset OrderedPhases.Defect

variable {p : ℕ} [Fact p.Prime] {I : Type} [DecidableEq I]
    {Y D : Type} [CommGroup Y] (v : Digits p Y) (e : Fin 3 ↪ I)

noncomputable def pad (x : Fin 3 → Y) (i : I) : Y :=
  if ∃ k, e k = i then x (Function.invFun e i) else v.pair 0 (v.high (x 1))

theorem pad_original (x : Fin 3 → Y) (k : Fin 3) : pad v e x (e k) = x k := by
  rw [pad, ite_eq_left (show ∃ l, e l = e k from ⟨k,rfl⟩), Function.leftInverse_invFun e.injective]

variable [Fintype I]

theorem pad_total (x : Fin 3 → Y) : total (rowLow v (pad v e x)) = v.total x := by
  have hs : (∑ i ∈ univ.image e, v.low (pad v e x i)) = ∑ i, v.low (pad v e x i) := by
    refine sum_subset (subset_univ _) (fun i _ hi => ?_)
    simp only [mem_image, mem_univ, true_and] at hi
    rw [pad, ite_eq_right hi, v.low_pair]
  change (∑ i, v.low (pad v e x i)) = ∑ k, v.low (x k)
  rw [← hs, sum_image e.injective.injOn]
  simp only [pad_original]

theorem pad_projection (j : I × ZMod p) :
    ∃ (k : Fin 3) (φ : Y → Y), ∀ x,
      readout v j (pad v e x) = φ (v.readout (k,j.2) x) := by
  obtain ⟨i,a⟩ := j
  by_cases hi : ∃ k, e k = i
  · obtain ⟨k,rfl⟩ := hi
    refine ⟨k,id,fun x => ?_⟩
    change pad v e x (e k) * v.shift (a * total (rowLow v (pad v e x))) = _
    rw [pad_original, pad_total]
    rfl
  refine ⟨1,fun y => v.pair 0 (v.high y),fun x => ?_⟩
  change pad v e x i * v.shift (a * total (rowLow v (pad v e x))) =
    v.pair 0 (v.high (v.readout (1,a) x))
  rw [pad_total, pad, ite_eq_right hi, v.pair_shift, v.readout_high]

variable [Fintype Y] [DecidableEq Y]

noncomputable def paddedWitness : (I → Y) → ℤ :=
  eval (fun x => Pi.single (pad v e x) (1 : ℤ)) v.witness

theorem eval_padded {A : Type*} [AddCommGroup A] (q : (I → Y) → A) :
    eval q (paddedWitness v e) = eval (q ∘ pad v e) v.witness := by
  have hu : paddedWitness v e = ∑ x, v.witness x • Pi.single (pad v e x) (1 : ℤ) := rfl
  rw [hu]
  simp only [map_sum, map_zsmul, eval_single]
  rfl

theorem padded_balanced [DecidableEq D] (ι : Y → D) :
    paddedWitness v e ∈ relations (fun j x => ι (readout v j x)) := by
  rw [relations, LinearMap.mem_ker, eval_padded, v.eval_witness]
  apply sub_eq_zero.mpr
  funext j
  obtain ⟨k,φ,hφ⟩ := pad_projection v e j
  simp only [Function.comp_apply, Pi.add_apply, Finset.sum_apply, incidence, hφ]
  exact v.column_sum (A := D → ℤ) (k,j.2) (fun y => Pi.single (ι (φ y)) (1 : ℤ))

theorem padded_mass :
    ∑ x, paddedWitness v e x * ((total (rowLow v x)).val : ℤ) = (p : ℤ) := by
  have he := eval_padded v e (fun x => ((total (rowLow v x)).val : ℤ))
  simp only [eval_apply, zsmul_eq_mul, Int.cast_id, Function.comp_apply, pad_total] at he
  exact he.trans v.witness_mass

theorem eval_paddedWitness :
    eval (target v) (paddedWitness v e) = 1 := by
  have h := (readout_visible (I := I) v id Function.injective_id).payoff_on_relations
    (padded_balanced v e id)
  rw [padded_mass, Int.ediv_self (Int.natCast_ne_zero.mpr
    (Fact.out : p.Prime).ne_zero), Int.cast_one] at h
  exact h

end OrderedPhases.Strategy
