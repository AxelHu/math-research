import BarrierPhase.Law
import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Measure.Real

/-!
# The infinite labelled tree

A vertex is addressed by the list of its child indices. The product
law splits into one root coordinate and one independent labelled
tree for each possible child.
-/

namespace BarrierPhase

open MeasureTheory Measure Set

noncomputable section

variable {Ω ι : Type*}

abbrev Tree (Ω ι : Type*) := List ι → Ω

def subtree (t : Tree Ω ι) (i : ι) : Tree Ω ι := fun w ↦ t (i::w)

namespace Prob

variable [Fintype Ω] [MeasurableSpace Ω] (P : Prob Ω)

def law : Measure Ω := ∑ u, ENNReal.ofReal (P.p u) • Measure.dirac u

instance : IsProbabilityMeasure P.law where
  measure_univ := by
    rw [law,Measure.finset_sum_apply]
    simp only [Measure.smul_apply,Measure.dirac_apply' _ MeasurableSet.univ,
      indicator_of_mem (mem_univ _) _,Pi.one_apply,smul_eq_mul,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ P.nonneg i),P.mass,ENNReal.ofReal_one]

theorem law_atom [MeasurableSingletonClass Ω] (u : Ω) : P.law {u} = ENNReal.ofReal (P.p u) := by
  classical
  rw [law,Measure.finset_sum_apply,Finset.sum_eq_single_of_mem u (Finset.mem_univ _)]
  · simp
  · intro v _ h
    simp [h]

def tree (ι : Type*) : Measure (Tree Ω ι) :=
  Measure.infinitePi fun _ : List ι ↦ P.law

instance : IsProbabilityMeasure (P.tree ι) := by unfold tree; infer_instance

end Prob

namespace Tree

universe u

private def Key {ι : Type u} : Option ι → Type u
  | none => PUnit
  | some _ => List ι

private def address (ι : Type u) : (Σ j : Option ι, Key j) ≃ List ι where
  toFun
    | ⟨none,_⟩ => []
    | ⟨some i,w⟩ => i::w
  invFun
    | [] => ⟨none,PUnit.unit⟩
    | i::w => ⟨some i,w⟩
  left_inv := by
    rintro ⟨_|i,w⟩
    · cases w
      rfl
    · rfl
  right_inv := by intro w; cases w <;> rfl

variable [MeasurableSpace Ω]

private def splitTree (Ω ι : Type*) [MeasurableSpace Ω] :
    Tree Ω ι ≃ᵐ ((j : Option ι) → Key j → Ω) :=
  (MeasurableEquiv.piCongrLeft (fun _ ↦ Ω) (address ι).symm).trans
    (MeasurableEquiv.piCurry (fun _ _ ↦ Ω))

private theorem split_apply (t : Tree Ω ι) (j : Option ι) (w : Key j) :
    splitTree Ω ι t j w = t (address ι ⟨j,w⟩) := by
  change Equiv.piCongrLeft (fun _ ↦ Ω) (address ι).symm t ⟨j,w⟩ = _
  rw [Equiv.piCongrLeft_apply_eq_cast]
  rfl

variable [Fintype Ω] (P : Prob Ω)

private theorem split_law :
    (P.tree ι).map (splitTree Ω ι) =
      infinitePi fun j : Option ι ↦ infinitePi fun _ : Key j ↦ P.law := by
  have h := infinitePi_map_piCongrLeft
    (fun _ : (Σ j : Option ι, Key j) ↦ P.law) (address ι).symm
  rw [splitTree,MeasurableEquiv.coe_trans,← Measure.map_map (by fun_prop) (by fun_prop)]
  unfold Prob.tree
  rw [h]
  exact infinitePi_map_piCurry (fun _ _ ↦ P.law)

def block (u : Ω) (E : ι → Set (Tree Ω ι)) :=
  {t : Tree Ω ι | t [] = u ∧ ∀ i, subtree t i ∈ E i}

variable [MeasurableSingletonClass Ω] [Fintype ι] {E : ι → Set (Tree Ω ι)}

omit [Fintype Ω] in
theorem block_measurable (u : Ω) (h : ∀ i, MeasurableSet (E i)) :
    MeasurableSet (block u E) := by
  have hsub (i : ι) : Measurable (fun t : Tree Ω ι ↦ subtree t i) :=
    measurable_pi_lambda _ fun w ↦ measurable_pi_apply (i::w)
  have hu : Measurable (fun t : Tree Ω ι ↦ t []) := measurable_pi_apply []
  change MeasurableSet (((fun t : Tree Ω ι ↦ t []) ⁻¹' {u}) ∩
    {t : Tree Ω ι | ∀ i, subtree t i ∈ E i})
  apply MeasurableSet.inter (hu (measurableSet_singleton u))
  rw [setOf_forall]
  exact MeasurableSet.iInter fun i ↦ hsub i (h i)

theorem block_prob (u : Ω) (h : ∀ i, MeasurableSet (E i)) :
    (P.tree ι).real (block u E) = P.p u * ∏ i, (P.tree ι).real (E i) := by
  let V : (j : Option ι) → Set (Key j → Ω)
    | none => {t | t PUnit.unit = u}
    | some i => E i
  have hm (j : Option ι) : MeasurableSet (V j) := by
    cases j with
    | none =>
      have he : Measurable (fun f : Key (none : Option ι) → Ω ↦ f PUnit.unit) :=
        measurable_pi_apply _
      exact he (measurableSet_singleton u)
    | some i => exact h i
  have he : block u E = (splitTree Ω ι) ⁻¹' (univ.pi V) := by
    ext t
    have h₀ : splitTree Ω ι t none PUnit.unit = t [] := split_apply t _ _
    have h₁ (i : ι) : splitTree Ω ι t (some i) = subtree t i :=
      funext fun w ↦ split_apply t (some i) w
    simp only [block,mem_setOf_eq,mem_preimage,mem_univ_pi,Option.forall]
    simp only [V,mem_setOf_eq,h₀,h₁]
    rfl
  have hr : (infinitePi fun _ : Key (none : Option ι) ↦ P.law) (V none) =
      ENNReal.ofReal (P.p u) := by
    rw [← P.law_atom u]
    have heval := infinitePi_map_eval
      (fun _ : Key (none : Option ι) ↦ P.law) PUnit.unit
    have hv := congrArg (fun μ : Measure Ω ↦ μ {u}) heval
    dsimp only at hv
    rw [Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton u)] at hv
    exact hv
  rw [Measure.real_def,he,← Measure.map_apply (splitTree Ω ι).measurable (.univ_pi hm),
    split_law,infinitePi_eq_pi,Measure.pi_pi,Fintype.prod_option,hr,
    ENNReal.toReal_mul,ENNReal.toReal_prod,ENNReal.toReal_ofReal (P.nonneg u)]
  rfl

end Tree

end

end BarrierPhase
