import CutOverlaps.PacketMask

/-! An independent fresh draw can replace one coordinate of the old
array without changing its product law. This merges the current
sample back into the old vector of original indices. -/

noncomputable section
open Finset
open scoped Classical RealInnerProductSpace
namespace CutOverlaps.Dictionary.Packet

open Transfer MeasureTheory
variable {E : Type*} {m : ℕ} (p : Fin m → Law E) (j : Fin m)

def refresh : (Fin (p j).size × Samples p) ≃ (Fin (p j).size × Samples p) where
  toFun z := (z.2 j,Function.update z.2 j z.1)
  invFun z := (z.2 j,Function.update z.2 j z.1)
  left_inv z := by simp
  right_inv z := by simp

def joint := (p j).mass.prod (Narrow.copies p)

instance joint_probability : IsProbabilityMeasure (joint p j) := by
  unfold joint
  infer_instance

theorem joint_atom (z : Fin (p j).size × Samples p) :
    (joint p j).real {z} = (p j).weight z.1 * ∏ i, (p i).weight (z.2 i) := by
  rw [joint,show ({z} : Set (Fin (p j).size × Samples p)) = {z.1} ×ˢ {z.2}
    from Set.singleton_prod_singleton.symm,measureReal_prod_prod,Narrow.atom]
  rfl

theorem refresh_mass (z : Fin (p j).size × Samples p) :
    (joint p j).real {refresh p j z} = (joint p j).real {z} := by
  rw [joint_atom,joint_atom,←mul_prod_erase _ _ (mem_univ j),
    ←mul_prod_erase univ (fun i => (p i).weight (z.2 i)) (mem_univ j)]
  have eq : ∏ i ∈ univ.erase j, (p i).weight ((refresh p j z).2 i) =
      ∏ i ∈ univ.erase j, (p i).weight (z.2 i) := by
    exact prod_congr rfl fun i hi => by simp [refresh,(mem_erase.mp hi).1]
  rw [eq]
  simp [refresh,mul_left_comm]

theorem refresh_law :
    MeasurePreserving (refresh p j) (joint p j) (joint p j) := by
  refine ⟨measurable_of_finite _,?_⟩
  apply Measure.ext_of_singleton
  intro z
  rw [Measure.map_apply (measurable_of_finite _) (measurableSet_singleton _)]
  have h : (refresh p j) ⁻¹' {z} = {refresh p j z} := by
    ext w
    exact (refresh p j).apply_eq_iff_eq_symm_apply
  rw [h]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (refresh_mass p j z)

theorem updated :
    MeasurePreserving (fun z : Fin (p j).size × Samples p => Function.update z.2 j z.1)
      (joint p j) (Narrow.copies p) := by
  have snd : MeasurePreserving Prod.snd (joint p j) (Narrow.copies p) :=
    ⟨measurable_snd,Measure.snd_prod⟩
  exact snd.comp (refresh_law p j)

end CutOverlaps.Dictionary.Packet
