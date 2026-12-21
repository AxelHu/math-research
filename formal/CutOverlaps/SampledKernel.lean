import CutOverlaps.AbsoluteMask

noncomputable section

/-! Enumerate the positive conditional atoms in a cell
of an actual finite probability space. On a null cell
one fixed fallback index suffices. -/

open MeasureTheory Finset
open scoped Classical
namespace CutOverlaps.Dictionary.Kernel
open Narrow

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (C : Set Ω)

def support := univ.filter (fun x => 0 < weight P C x)

def point (i : Fin (support P C).card) := ((support P C).equivFin.symm i).val

omit [MeasurableSingletonClass Ω] [IsProbabilityMeasure P] in
theorem positive (i : Fin (support P C).card) : 0 < weight P C (point P C i) :=
  (mem_filter.mp ((support P C).equivFin.symm i).property).2

omit [IsProbabilityMeasure P] in
theorem member (i : Fin (support P C).card) : point P C i ∈ C := by
  by_contra h
  have pos := positive P C i
  rw [restricted,if_neg h] at pos
  exact lt_irrefl _ pos

theorem sum (f : Ω → ℝ) :
    ∑ i, weight P C (point P C i) * f (point P C i) = ∫ x in C, f x ∂P := by
  rw [Odds.sum_rule]
  let u (x : Ω) := weight P C x*f x
  refine Eq.trans (b := ∑ x ∈ support P C, u x) ?_ ?_
  · refine sum_bij (fun i _ => point P C i)
      (fun i _ => ((support P C).equivFin.symm i).property) ?_ ?_ (fun _ _ => rfl)
    · exact fun _ _ _ _ eq => (support P C).equivFin.symm.injective (Subtype.ext eq)
    exact fun x hx => ⟨(support P C).equivFin ⟨x,hx⟩,mem_univ _,by simp [point]⟩
  refine sum_subset (subset_univ _) fun x hx out => ?_
  have z := le_antisymm (le_of_not_gt (fun h => out (mem_filter.mpr ⟨hx,h⟩)))
    (Odds.weight_nn P C x)
  exact mul_eq_zero_of_left z _

def share (i : Fin (support P C).card) := weight P C (point P C i) / P.real C

omit [MeasurableSingletonClass Ω] [IsProbabilityMeasure P] in
theorem full (h : 0 < P.real C) (i : Fin (support P C).card) : 0 < share P C i :=
  div_pos (positive P C i) h

theorem unit (h : 0 < P.real C) : ∑ i, share P C i = 1 := by
  have e := sum P C (fun _ => 1)
  simp only [setIntegral_const,smul_eq_mul,mul_one] at e
  unfold share
  rw [←sum_div,e,div_self h.ne']

def sample : Law Ω :=
  if h : 0 < P.real C then Law.build (share P C) (full P C h) (unit P C h) (point P C)
  else Law.build (fun _ : Fin 1 => 1) (fun _ => by norm_num)
    (by simp) (fun _ => Classical.choice (nonempty_of_isProbabilityMeasure P))

theorem supported (h : 0 < P.real C) (i : Fin (sample P C).size) :
    (sample P C).value i ∈ C := by
  revert i
  rw [sample,dif_pos h]
  exact member P C

theorem mean (h : 0 < P.real C) (f : Ω → ℝ) :
    (sample P C).mean f = (∫ x in C, f x ∂P) / P.real C := by
  rw [sample,dif_pos h,Law.mean,←sum P C f,sum_div]
  change ∑ i : Fin (support P C).card, _ = _
  exact sum_congr rfl fun i _ => by
    rw [Law.build_weight]
    exact div_mul_eq_mul_div _ _ _

end CutOverlaps.Dictionary.Kernel

/-! Finite cell conditionals and the sigma-algebra
of all unions of cells. The formulas below tolerate
null cells and cells containing null points. -/

open MeasureTheory Set
open scoped Classical
namespace CutOverlaps.Dictionary.Kernel

variable {Ω E : Type*} [m₀ : MeasurableSpace Ω] (D : Cells Ω)

abbrev space : MeasurableSpace Ω where
  MeasurableSet' A := ∀ x, ∀ y ∈ D.atPoint x, x ∈ A ↔ y ∈ A
  measurableSet_empty := fun _ _ _ => Iff.rfl
  measurableSet_compl := fun _ h x y hy => not_congr (h x y hy)
  measurableSet_iUnion := by
    intro f h x y hy
    rw [mem_iUnion,mem_iUnion]
    exact exists_congr fun i => h i x y hy

def reads (f : Ω → E) := ∀ x, ∀ y ∈ D.atPoint x, f y = f x

theorem measurable [MeasurableSpace E] {f : Ω → E} (h : reads D f) :
    Measurable[space D] f := by
  intro U _ x y hy
  rw [Set.mem_preimage,Set.mem_preimage,h x y hy]

theorem cell {S C : Set Ω} (hS : MeasurableSet[space D] S) (hC : C ∈ D.parts) :
    S ∩ C = C ∨ S ∩ C = ∅ := by
  obtain ⟨x,rfl⟩ := D.represented hC
  by_cases h : x ∈ S
  · exact Or.inl (inter_eq_right.mpr (fun y hy => (hS x y hy).mp h))
  exact Or.inr (Set.eq_empty_of_forall_notMem (fun y hy => h ((hS x y hy.2).mpr hy.1)))

variable [MeasurableSingletonClass Ω] [Fintype Ω] (P : Measure Ω) [IsProbabilityMeasure P]

theorem sub : space D ≤ m₀ := fun A _ => (Set.toFinite A).measurableSet

theorem on_cell (g : Ω → ℝ) (C : Set Ω) (hC : C ∈ D.parts) :
    (∫ x in C, (sample P (D.atPoint x)).mean g ∂P) = ∫ x in C, g x ∂P := by
  rcases (measureReal_nonneg (μ := P) (s := C)).eq_or_lt with e|live
  · have null := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp e.symm
    rw [setIntegral_measure_zero _ null,setIntegral_measure_zero _ null]
  have eq : EqOn (fun x => (sample P (D.atPoint x)).mean g)
      (fun _ => (sample P C).mean g) C := by
    intro x hx
    exact congrArg (fun A => (sample P A).mean g) (D.eq_of_mem hC hx)
  rw [setIntegral_congr_fun (D.part_meas hC) eq,setIntegral_const,smul_eq_mul,mean P C live g,
    mul_div_cancel₀ _ live.ne']

theorem conditional (g : Ω → ℝ) :
    (fun x => (sample P (D.atPoint x)).mean g) =ᵐ[P] P[g | space D] := by
  refine ae_eq_condExp_of_forall_setIntegral_eq (sub D) Integrable.of_finite
    (fun _ _ _ => Integrable.of_finite) ?_ ?_
  · intro S hS _
    have ms := sub D S hS
    rw [D.integral_sum P ms Integrable.of_finite,D.integral_sum P ms Integrable.of_finite]
    refine Finset.sum_congr rfl fun C hC => ?_
    rcases cell D hS hC with full|none
    · rw [full,on_cell D P g C hC]
    rw [none,setIntegral_empty,setIntegral_empty]
  refine (measurable D ?_).aestronglyMeasurable
  exact fun _ _ h => congrArg (fun A => (sample P A).mean g) (D.stable h)

theorem expectation (g : Ω → ℝ) :
    (∫ x, (sample P (D.atPoint x)).mean g ∂P) = ∫ x, g x ∂P :=
  (integral_congr_ae (conditional D P g)).trans (integral_condExp (sub D))

end CutOverlaps.Dictionary.Kernel
