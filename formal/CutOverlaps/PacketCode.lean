import CutOverlaps.CubeEntropy

/-! Reading a finite label with any subprobability code. The alphabet
of potential messages can be infinite. -/

noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace CutOverlaps.Dictionary.Packet

open MeasureTheory Cells
variable {F I : Type*} [MeasurableSpace F] [MeasurableSingletonClass F]
variable [Fintype F] (P : Measure F) [IsProbabilityMeasure P] (f : F → I)

def density (a : I) := P.real {x | f x = a}

theorem pool (g : I → ℝ) :
    ∫ x, g (f x) ∂P = ∑ a ∈ univ.image f, density P f a * g a := by
  have maps (x) (hx : x ∈ univ) : f x ∈ univ.image f := mem_image_of_mem _ hx
  rw [integral_fintype Integrable.of_finite,←sum_fiberwise_of_maps_to maps]
  refine sum_congr rfl fun a _ => ?_
  have e : density P f a = ∑ x ∈ univ.filter (fun x => f x = a), P.real {x} := by
    let S := {x | f x = a}
    rw [density,←integral_indicator_one (Set.to_countable S).measurableSet,
      integral_fintype Integrable.of_finite,sum_filter]
    exact sum_congr rfl fun x _ => by
      simp only [smul_eq_mul,Set.indicator,S,Set.mem_setOf_eq,Pi.one_apply,mul_ite,mul_one,mul_zero]
  rw [e,sum_mul]
  exact sum_congr rfl fun x hx => by
    rw [smul_eq_mul,(mem_filter.mp hx).2]

theorem subcode (q : I → ℝ) (hq : ∀ a, 0 < q a)
    (hs : ∑ a ∈ univ.image f, q a ≤ 1) :
    price P f ≤ ∫ x, bits (q (f x)) ∂P := by
  have one : ∑ a ∈ univ.image f, density P f a = 1 := by
    simpa only [integral_const,probReal_univ,one_smul,mul_one] using
      (pool P f (fun _ => 1)).symm
  have db (x : F) : score P Set.univ (label f) (blank _) x = bits (density P f (f x)) := by
    simp only [score,pointCost,pair_unit,blank_at,Set.univ_inter,probReal_univ,
      show bits 1 = 0 by simp [bits],sub_zero]
    rfl
  rw [price,entropy,setIntegral_univ]
  simp_rw [db]
  rw [pool P f (fun a => bits (density P f a)),pool P f (fun a => bits (q a))]
  have h := gibbs_row _ (fun _ _ => measureReal_nonneg) one
    (fun a _ => (hq a).le) hs (fun a _ _ => hq a)
  simpa only [show bits 1 = 0 by simp [bits],sub_zero] using h

end CutOverlaps.Dictionary.Packet
