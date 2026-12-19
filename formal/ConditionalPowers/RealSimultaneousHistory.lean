import ConditionalPowers.VaryingSurprise
import ConditionalPowers.OffsetRates
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Finset Real
open scoped Classical
namespace ConditionalPowers.RealSimultaneousHistory
open RealStopTree RealPathWeights VaryingLabelCap VaryingSurprise OffsetRates
variable {X : Type*} [MeasurableSpace X] {V : ℕ→Type*}
  [∀ n,Fintype (V n)] [∀ n,MeasurableSpace (V n)] [∀ n,MeasurableSingletonClass (V n)]
  {C J : Type*} [Fintype C] [DecidableEq J]

theorem live_mass (μ : Measure X) [IsProbabilityMeasure μ] (W : ∀ n,X→V n)
    (hw : ∀ n,Measurable (W n)) (n : ℕ) : ∑ i:Live μ W n,weight μ W n i.val=1 := by
  classical
  let s := univ.filter (fun i:V n=>0<weight μ W n i)
  rw [←sum_subtype s (fun i=>by simp [s]) (weight μ W n)]
  have ht := sum_measureReal_preimage_singleton (μ:=μ) (f:=W n) univ (fun j _=>hw n (measurableSet_singleton j))
  have ht' : ∑ i,weight μ W n i=1 := by simpa [weight] using ht
  rw [←ht']
  apply sum_subset (subset_univ _)
  intro i _ hi
  exact le_antisymm (not_lt.mp (fun h=>hi (mem_filter.mpr ⟨mem_univ _,h⟩))) measureReal_nonneg

/-- There is one deletion of original terminal histories for the entire
finite net, before both the target and its admissible windows are chosen.
All weights, local probabilities and predictable labels refer to the
given refining partitions of the original probability space. -/
theorem simultaneous (μ : Measure X) [IsProbabilityMeasure μ] (W : ∀ n,X→V n)
    (hw : ∀ n,Measurable (W n)) (par : ∀ n,V (n+1)→V n) (href : ∀ n x,par n (W (n+1) x)=W n x)
    (lab : C→∀ n,Live μ W n→Live μ W (n+1)→J) (N : ℕ) {u δ D B : ℝ} (hδ : 0≤δ) (hD : 0<D) (hB : 0<B) :
    let e := prob μ W par
    let q := fun c n i y=>∑ j,if lab c n i j=y then e n i j else 0
    let L := fun c n i j=>-log (q c n i (lab c n i j))
    let m := fun c n i=>∑ j,e n i j*L c n i j
    (∀ c n,n<N → ∀ i,u+δ≤m c n i) →
    (∀ c n,n<N → ∀ i j,e n i j≠0 → |m c n i-L c n i j|≤D) →
    ∃ bad : Finset (Live μ W N),
      (∑ i∈bad,weight μ W N i.val)≤(Fintype.card C:ℝ)*exp (-(δ^2/(2*D^2))*N) ∧
      ∀ (c:C) (win : ∀ n,Live μ W n→Finset J)
        (_ : ∀ n<N,∀ i,((win n i).card:ℝ)≤B),
        let ok := flag (parent μ W hw par href) (fun n i j=>decide (lab c n i j∈win n i))
        (∑ i with i∉bad ∧ ok N i=true,weight μ W N i.val)≤exp (-((u-log B)*N)) := by
  classical
  intro e q L m hmean hdev
  let r := fun n (i:Live μ W n)=>weight μ W n i.val
  let father := parent μ W hw par href
  let info := fun c=>total father (L c)
  let rare := fun c=>univ.filter (fun i=>info c N i≤u*N)
  let bad := univ.filter (fun i=>∃ c,i∈rare c)
  have hp (n) (i:Live μ W n) : 0≤r n i := i.2.le
  have hk (n) (i:Live μ W n) (j:Live μ W (n+1)) : 0≤e n i j := by
    change 0 ≤ (if par n j.val=i.val then weight μ W (n+1) j.val/weight μ W n i.val else 0)
    split
    · exact div_nonneg j.2.le i.2.le
    · rfl
  have hpar (n) (i:Live μ W n) (j:Live μ W (n+1)) (h:e n i j≠0) : father n j=i :=
    (positive_parent μ W hw par href n i j).mp h
  have ht : ∑ i,r 0 i≤1 := (live_mass μ W hw 0).le
  have hrec := mass_recurrence μ W hw par href
  refine ⟨bad,?_,?_⟩
  · apply cover_offset_mass (r N) (hp N) bad rare
    · intro i hi
      exact (mem_filter.mp hi).2
    · intro c
      exact low r e father hp hk hpar ht hrec (normalized μ W hw par href) (lab c) N hδ hD (hmean c) (hdev c)
  · intro c win hc ok
    have H := window_cap r e father hp hk hpar ht hrec (lab c) win N hB hc u
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _=>hp N i)).trans H
    intro i hi
    obtain ⟨hb,hok⟩ := (mem_filter.mp hi).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,hok,le_of_lt (lt_of_not_ge ?_)⟩
    intro hn
    exact hb (mem_filter.mpr ⟨mem_univ _,c,mem_filter.mpr ⟨mem_univ _,hn⟩⟩)
#print axioms simultaneous
end ConditionalPowers.RealSimultaneousHistory
