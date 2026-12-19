import ConditionalPowers.ActualDeficiencyBudget
import ConditionalPowers.ChosenDeficientWitness
import Mathlib.Tactic
noncomputable section
open Set Real Finset MeasureTheory
open scoped Classical ENNReal
namespace ConditionalPowers.FewTerminalSlabs
open RealStopTree HistoryConcentration
variable {X C D:Type*} [MeasurableSpace X] [Fintype C] [MeasurableSpace C] [MeasurableSingletonClass C]
    {V:ℕ→Type*} [∀ n,Fintype (V n)] [∀ n,MeasurableSpace (V n)] [∀ n,MeasurableSingletonClass (V n)]

/-- Rarity with no input estimates under rare-cell conditioning.
All inputs are ordinary, unconditioned geometric caps for a prescribed
cell and a prescribed (cell, slab) pair, using one preselected mark.
The event in the conclusion uses the original doubly conditioned law. -/
theorem few (μ:Measure X) [IsProbabilityMeasure μ] (W:∀ n,X→V n) (hw:∀ n,Measurable (W n))
    (par:∀ n,V (n+1)→V n) (href:∀ n x,par n (W (n+1) x)=W n x)
    (cell:X→C) (hc:Measurable cell) (mark:∀ n,V n→V (n+1)→Bool)
    (S:ℕ→D→Set X) (hS:∀ n d,MeasurableSet (S n d))
    (N:ℕ) (J k ρ δ γ τ q K:ℝ) (hJ:0≤J) (hk:0≤k) (hρ:0≤ρ) (hδ:0≤δ) (hγ:0≤γ)
    (hγτ:τ≤γ/8) (hρ':ρ≤γ/4*δ/8) (hτ:k*τ≤γ/4*δ/8) (hK:1≤K)
    (hmark:∀ n<N,∀ i,μ.real ((W n ⁻¹' {i})∩{x|mark n i (W (n+1) x)=true})≤q*weight μ W n i)
    (hbasic:∀ c n,n<N → ∀ i,μ.real ((W n ⁻¹' {i})∩{x|mark n i (W (n+1) x)=false ∧
        ∃ z,W n z=i ∧ W (n+1) z=W (n+1) x ∧ cell z=c})≤K*exp (-(J*(k-ρ)))*weight μ W n i)
    (hjoint:∀ c n,n<N → ∀ i d,μ.real ((W n ⁻¹' {i})∩{x|mark n i (W (n+1) x)=false ∧
        ∃ z,W n z=i ∧ W (n+1) z=W (n+1) x ∧ cell z=c ∧ z∈S n d})≤K*exp (-(J*(k+δ)))*weight μ W n i) :
    let θ:=fun c n i=>ProbabilityTheory.cond (ProbabilityTheory.cond μ (cell ⁻¹' {c})) (W n ⁻¹' {i})
    let defc:=fun x=>∑ n∈range N,bit (decide (∃ d,(3/4:ℝ)<(θ (cell x) n (W n x)).real (S n d)))
    let t:=log 2
    let a:=log (1+(1:ℝ)/4*(exp t-1))
    μ.real {x|γ*N≤defc x}≤exp (-(t*τ-q)*N)+exp (-(t/2-a)*γ*N)+
      (Fintype.card C:ℝ)*((3*K)^N*exp (-((N:ℝ)*J*(k+3*(γ/4)*δ/4)))) := by
  classical
  intro θ defc t a
  let basic:=fun (c:C) n (i:V n) (j:V (n+1))=>decide (∃ z,W n z=i ∧ W (n+1) z=j ∧ cell z=c)
  choose act miss H using fun (c:C) n (i:V n)=>ChosenDeficientWitness.choose μ (cell ⁻¹' {c}) (W n ⁻¹' {i})
    (hc (measurableSet_singleton c)) (hw n (measurableSet_singleton i)) (W (n+1)) (S n) (hS n)
  have eq (c:C) n (i:V n):act c n i=decide (∃ d,(3/4:ℝ)<(θ c n i).real (S n d)) :=
    Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using (H c n i).1)
  have G:=ActualDeficiencyBudget.few μ W hw par href cell hc mark basic act miss N J k ρ δ γ τ q K hJ hk hρ hδ hγ hγτ hρ' hτ hK
    (fun x n _=>decide_eq_true ⟨x,rfl,rfl,rfl⟩) (fun c n i=>(H c n i).2.1) hmark
    (by intros;simpa only [basic,decide_eq_true_eq] using hbasic _ _ ‹_› _) (by
      intro c n hn i ha
      obtain ⟨d,_,hd,_⟩:=(H c n i).2.2 ha
      refine (measureReal_mono (μ:=μ) (s₂:=(W n ⁻¹' {i})∩{x|mark n i (W (n+1) x)=false ∧
        ∃ z,W n z=i ∧ W (n+1) z=W (n+1) x ∧ cell z=c ∧ z∈S n d}) ?_).trans (hjoint c n hn i d)
      rintro x ⟨hx,hm,_,hf⟩
      obtain ⟨z,hc',hi,he,hs⟩:=(hd _).mp hf
      exact ⟨hx,hm,z,hi,he,hc',hs⟩) (fun c _ n _ i hi=>by
      obtain ⟨_,_,_,hb⟩:=(H c n i).2.2 hi
      exact hb)
  simpa only [eq] using G
#print axioms few
end ConditionalPowers.FewTerminalSlabs
