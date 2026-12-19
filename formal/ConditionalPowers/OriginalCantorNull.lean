import ConditionalPowers.OriginalCantorCoding
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic
noncomputable section
open Function Set MeasureTheory Metric
open scoped ENNReal Pointwise
namespace ConditionalPowers.OriginalCantorNull
open OriginalCantorCoding
theorem attractor {r:ℝ} (hr:0<r) (h:r<1/2):
    let K:=range (code r)
    IsCompact K ∧ K.Nonempty ∧ K⊆r • K ∪ ((1-r) +ᵥ (r • K)) ∧ volume K=0:=by
  intro K
  have one:r<1:=by linarith
  have comp:IsCompact K:=isCompact_range (OriginalCantorCoding.continuous hr.le one)
  have sub:K⊆r • K ∪ ((1-r) +ᵥ (r • K)):=by
    rintro _ ⟨x,rfl⟩
    have z:=recur hr.le one x
    have mem:r*code r (shift x)∈r • K:=⟨_,mem_range_self _,rfl⟩
    have hd:x 0=0 ∨ x 0=1:=by omega
    rcases hd with a|a
    · left;simpa [z,a,digit] using mem
    · right;refine ⟨r*code r (shift x),mem,?_⟩
      simpa [a,digit] using z.symm
  refine ⟨comp,range_nonempty _,sub,?_⟩
  set z:=volume K
  have fin:z≠∞:=comp.measure_lt_top.ne
  have bound:z≤volume (r • K)+volume ((1-r) +ᵥ (r • K)):= (measure_mono sub).trans (measure_union_le ..)
  rw [measure_vadd,Measure.addHaar_smul_of_nonneg volume hr.le,Module.finrank_self,pow_one] at bound
  have real:=ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin,ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin⟩) bound
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top fin),ENNReal.toReal_mul,ENNReal.toReal_ofReal hr.le] at real
  by_contra hz
  have pos:=ENNReal.toReal_pos hz fin
  nlinarith
#print axioms attractor
end ConditionalPowers.OriginalCantorNull
