import ConditionalPowers.WholePrefixDeletion
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Finset Real
open scoped Classical
namespace ConditionalPowers.RealEntropyRestricted
open RealStopTree RealPathWeights VaryingLabelCap VaryingSurprise OffsetRates
variable {X : Type*} [MeasurableSpace X] {V : ℕ→Type*}
  [∀ n,Fintype (V n)] [∀ n,MeasurableSpace (V n)] [∀ n,MeasurableSingletonClass (V n)]
  {C J : Type*} [Fintype C] [DecidableEq J]

/-- There is one deletion of original terminal histories for the entire
finite net, before both the target and its admissible windows are chosen.
All weights, local probabilities and predictable labels refer to the
given refining partitions of the original probability space. -/
theorem restricted (μ : Measure X) [IsProbabilityMeasure μ] (W : ∀ n,X→V n)
    (hw : ∀ n,Measurable (W n)) (par : ∀ n,V (n+1)→V n) (href : ∀ n x,par n (W (n+1) x)=W n x)
    (lab : C→∀ n,Live μ W n→Live μ W (n+1)→J) (N : ℕ) {u δ D B : ℝ} (hδ : 0≤δ) (hD : 0<D) (hB : 0<B) :
    let e := prob μ W par
    let q := fun c n i y=>∑ j,if lab c n i j=y then e n i j else 0
    let L := fun c n i j=>-log (q c n i (lab c n i j))
    let m := fun c n i=>∑ j,e n i j*L c n i j
    (∀ c n,n<N → ∀ i,u+δ≤m c n i) →
    (∀ c n,n<N → ∀ i j,e n i j≠0 → |m c n i-L c n i j|≤D) →
    ∃ bad : Finset (Live μ W N),
      μ.real (WholePrefixDeletion.event W N bad)≤(Fintype.card C:ℝ)*exp (-(δ^2/(2*D^2))*N) ∧
      ∀ (c:C) (win : ∀ n,Live μ W n→Finset J)
        (_ : ∀ n<N,∀ i,((win n i).card:ℝ)≤B),
        let ok := flag (parent μ W hw par href) (fun n i j=>decide (lab c n i j∈win n i))
        ∀ E : Set X, (∀ (x:X) (i:Live μ W N),W N x=i.val → x∈E → ok N i=true) →
          (μ.restrict (WholePrefixDeletion.event W N bad)ᶜ).real E≤exp (-((u-log B)*N)) := by
  classical
  intro e q L m hm hd
  obtain ⟨bad,hbad,hcap⟩ := RealSimultaneousHistory.simultaneous μ W hw par href lab N hδ hD hB hm hd
  refine ⟨bad,(WholePrefixDeletion.event_mass μ W hw N bad).le.trans hbad,?_⟩
  intro c win hwin ok E hE
  let hit := univ.filter (fun i:Live μ W N=>i∉bad ∧ ok N i=true)
  refine (WholePrefixDeletion.restricted_test μ W hw N bad hit E ?_).trans (hcap c win hwin)
  intro x i hx hxe hb
  exact mem_filter.mpr ⟨mem_univ _,hb,hE x i hx hxe⟩
#print axioms restricted
end ConditionalPowers.RealEntropyRestricted
