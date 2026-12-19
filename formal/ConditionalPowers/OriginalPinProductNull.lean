import ConditionalPowers.OriginalProductAnalyticNull
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Algebra.Module.Equiv
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Function
namespace ConditionalPowers.OriginalPinProductNull
variable {X:Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X]
def familyNull (μ:Measure X) (D:Set X):Prop:=∀ f:X→ℝ,AnalyticOnNhd ℝ f D → (∃ x∈D,f x≠0) → ∀ᵐ x ∂μ.restrict D,f x≠0
/-- Scalar analytic nullity for every finite tuple of independent pins
on a genuine product of open patches; each pin may use a different
finite measure. No joint null-set theorem is assumed. -/
theorem finite (n:ℕ) (μ:Fin n→Measure X) [∀ i,IsFiniteMeasure (μ i)] (D:Fin n→Set X) (op:∀ i,IsOpen (D i))
    (null:∀ i,familyNull (μ i) (D i))
    (f:(Fin n→X)→ℝ) (af:AnalyticOnNhd ℝ f (univ.pi D)) (w:∃ z∈univ.pi D,f z≠0):
    ∀ᵐ z ∂(Measure.pi μ).restrict (univ.pi D),f z≠0:=by
  classical
  induction n with
  | zero=>
    obtain ⟨z,_,nz⟩:=w
    exact ae_of_all _ (fun x=>Subsingleton.elim z x ▸ nz)
  | succ n ih=>
    let tail:=fun i:Fin n=>D i.succ
    let mt:=fun i:Fin n=>μ i.succ
    let R:=univ.pi tail
    let E:=Fin.consEquivL ℝ (fun _:Fin (n+1)=>X)
    let M:=MeasurableEquiv.piFinSuccAbove (fun _:Fin (n+1)=>X) 0
    have eo (v:X×(Fin n→X)):E v=M.symm v:=by
      funext i;refine Fin.cases ?_ (fun j=>?_) i
      · simp [E,M]
      · simp [E,M]
    have inc (v:X×(Fin n→X)) (hv:v∈D 0×ˢR):E v∈univ.pi D:=by
      intro i _;refine Fin.cases ?_ (fun j=>?_) i
      · simpa [E] using hv.1
      · simpa [E] using hv.2 j (mem_univ _)
    have back (z:Fin (n+1)→X) (hz:z∈univ.pi D):E.symm z∈D 0×ˢR:=⟨hz 0 (mem_univ _),fun j _=>hz j.succ (mem_univ _)⟩
    obtain ⟨z,hz,nz⟩:=w
    have prod:=OriginalProductAnalyticNull.product (μ 0) (Measure.pi mt) (D 0) R (op _) (isOpen_set_pi (finite_univ) (fun i _=>op i.succ))
      (null 0) (fun g ag hit=>ih mt tail (fun i=>op i.succ) (fun i=>null i.succ) g ag hit)
      (fun v=>f (E v)) (fun v hv=>(af (E v) (inc v hv)).comp (E.analyticAt v))
      ⟨E.symm z,back z hz,by simpa using nz⟩
    have mp:=measurePreserving_piFinSuccAbove (fun i=>(μ i).restrict (D i)) (0:Fin (n+1))
    have law:(Measure.pi (fun i=>(μ i).restrict (D i))).map M=((μ 0).restrict (D 0)).prod ((Measure.pi mt).restrict R):=by
      rw [Measure.restrict_pi_pi];simpa only [Fin.zero_succAbove] using mp.map_eq
    rw [←law] at prod
    rw [Measure.restrict_pi_pi]
    have tr:=ae_of_ae_map M.measurable.aemeasurable prod
    exact tr.mono (fun x hx=>by simpa only [eo,M.symm_apply_apply] using hx)
#print axioms finite
end ConditionalPowers.OriginalPinProductNull
