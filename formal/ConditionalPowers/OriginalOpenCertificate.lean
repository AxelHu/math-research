import ConditionalPowers.OriginalOpenCapacity
import Mathlib.Tactic
noncomputable section
open Set Function MeasureTheory Filter Topology
open scoped ENNReal
namespace ConditionalPowers.OriginalOpenCertificate
open OriginalOpenCapacity OriginalFrostmanCapacity
variable {Y:Type*} [MetricSpace Y]
def capacity (c:Set Y→ℝ) (pos:∀ U,0≤c U)
    (ssa:∀ U V,IsOpen U → IsOpen V → c (U∪V)+c (U∩V)≤c U+c V)
    (continuity:∀ U:ℕ→Set Y,(∀ n,IsOpen (U n)) → Monotone U → ∀ t:ℝ,(∀ n,c (U n)≤t) → c (⋃ n,U n)≤t):
    Capacity Y where
  mass S:=ENNReal.ofReal (outer c S)
  monotone:=fun _ _ h=>ENNReal.ofReal_le_ofReal (mono c pos h)
  below U up:=by
    let B:=⨆ n:ℕ,ENNReal.ofReal (outer c (U n))
    by_cases inf:B=⊤
    · change _≤B;rw [inf];exact le_top
    have bd (n):outer c (U n)≤B.toReal:=(ENNReal.ofReal_le_iff_le_toReal inf).mp (le_iSup (fun n=>ENNReal.ofReal (outer c (U n))) n)
    exact (ENNReal.ofReal_le_iff_le_toReal inf).mpr (below c pos ssa continuity up bd)
  above K anti cp:=by
    let a:=⨅ n:ℕ,ENNReal.ofReal (outer c (K n))
    have fin:a≠⊤:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top (iInf_le (fun n=>ENNReal.ofReal (outer c (K n))) 0)
    have real:a.toReal≤outer c (⋂ n,K n):=by
      apply le_ciInf;intro U
      obtain ⟨n,sub⟩:=compact_side anti cp U.property.1 U.property.2
      have nn:0≤outer c (K n):=le_ciInf fun V=>pos _
      have le:=ENNReal.toReal_mono ENNReal.ofReal_ne_top (iInf_le (fun n=>ENNReal.ofReal (outer c (K n))) n)
      rw [ENNReal.toReal_ofReal nn] at le
      exact le.trans (le_open c pos U.property.1 sub)
    simpa only [ENNReal.ofReal_toReal fin] using ENNReal.ofReal_le_ofReal real
#print axioms capacity
end ConditionalPowers.OriginalOpenCertificate
