import ConditionalPowers.MovingStrictDirections
import ConditionalPowers.PhysicalJointRows
import ConditionalPowers.SurjectiveWindow
import Mathlib.Tactic
noncomputable section
open Set Real Filter Topology Metric
open scoped Classical
namespace ConditionalPowers.OriginalStrictWindow
open PhysicalJointRows
variable {F:Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
omit [FiniteDimensional ℝ F] in
theorem onto_open {k:ℕ}:IsOpen {P:F→L[ℝ]E k|Function.Surjective P} := by
  rw [isOpen_iff_mem_nhds];intro P hP
  obtain ⟨_,_,H⟩:=SurjectiveWindow.right_inverses P hP
  filter_upwards [H] with Q hQ
  obtain ⟨S,hs,_⟩:=hQ
  exact fun y=>⟨S y,congrArg (fun A:E k→L[ℝ]E k=>A y) hs⟩

/-- Obtain a single strict margin over the incidence set of true
orthogonal unit rows; *after* fixing the requested small base loss,
obtain a compact neighbourhood still consisting of surjections. -/
theorem window {k:ℕ} (K:Set (F→L[ℝ]E k)) (hK:IsCompact K) (hs:∀ P∈K,Function.Surjective P)
    (D:(F→L[ℝ]E k)→ℝ) (J:((F→L[ℝ]E k)×sphere (0:F) 1)→ℝ) (hD:LowerSemicontinuous D) (hJ:LowerSemicontinuous J)
    (hfull:∀ P∈K,D P=k)
    (hstrict:∀ (P:F→L[ℝ]E k),P∈K → ∀ v:sphere (0:F) 1,P v.val=0 → (k:ℝ)<J (P,v)) :
    ∃ δ:ℝ,0<δ ∧ ∀ ρ:ℝ,0<ρ → ∃ S:Set (F→L[ℝ]E k),IsCompact S ∧ K⊆interior S ∧
      (∀ P∈S,Function.Surjective P) ∧ (∀ P∈S,(k:ℝ)-ρ<D P) ∧
      ∀ P∈S,∀ v:sphere (0:F) 1,P v.val=0 → (k:ℝ)+δ<J (P,v) := by
  let Q: Set ((F→L[ℝ]E k)×sphere (0:F) 1):={z|z.1 z.2.val=0}
  have hc:IsClosed Q:=MovingStrictDirections.closed_kernel
  obtain ⟨δ,hδ,O,hO,hKO,H⟩:=MovingStrictDirections.margin K hK Q hc J hJ k (fun z hz h=>hstrict _ h _ hz)
  refine ⟨δ,hδ,?_⟩;intro ρ hρ
  let U:=(O∩D ⁻¹' Ioi ((k:ℝ)-ρ))∩{P:F→L[ℝ]E k|Function.Surjective P}
  have hU:IsOpen U:=(hO.inter (hD.isOpen_preimage _)).inter onto_open
  have hKU:K⊆U:=by intro P hP;refine ⟨⟨hKO hP,?_⟩,hs P hP⟩;change (k:ℝ)-ρ<D P;rw [hfull P hP];linarith
  obtain ⟨S,hS,hKS,hSU⟩:=exists_compact_between hK hU hKU
  exact ⟨S,hS,hKS,fun _ hp=>(hSU hp).2,fun _ hp=>(hSU hp).1.2,fun P hp v hv=>H (P,v) hv (hSU hp).1.1⟩
#print axioms window
end ConditionalPowers.OriginalStrictWindow
