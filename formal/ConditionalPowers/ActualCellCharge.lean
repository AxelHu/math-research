import ConditionalPowers.StoppedHistoryTests
import ConditionalPowers.NodeTestMass
import ConditionalPowers.HistoryCounting
import Mathlib.Tactic
noncomputable section
open Real Finset MeasureTheory Set
open scoped Classical
namespace ConditionalPowers.ActualCellCharge
open RealStopTree HistoryCounting StoppedHistoryTests NodeTestMass
variable {X C:Type*} [MeasurableSpace X] [Fintype C] {V:ℕ→Type*}
  [∀ n,Fintype (V n)] [∀ n,MeasurableSpace (V n)] [∀ n,MeasurableSingletonClass (V n)]

omit [Fintype C] in
/-- In this budget the classes are tested under the *original* law,
not the probability conditioned on the rare terminal cell. Unreachable
or inadmissible children can use the free class. -/
theorem row_budget (μ:Measure X) [IsFiniteMeasure μ] (W:∀ n,X→V n) (hw:∀ n,Measurable (W n))
    (par:∀ n,V (n+1)→V n) (href:∀ n x,par n (W (n+1) x)=W n x)
    (n:ℕ) (i:V n) (tag:V (n+1)→Fin 3) (price:Fin 3→ℝ) (K:ℝ)
    (h:∀ q,μ.real ((W n ⁻¹' {i})∩{x|tag (W (n+1) x)=q})≤K*exp (-price q)*weight μ W n i) :
    (∑ j with par n j=i,weight μ W (n+1) j*exp (price (tag j)))≤(3*K)*weight μ W n i := by
  classical
  let p:=fun j=>if par n j=i then weight μ W (n+1) j else 0
  have hh (q:Fin 3) : (∑ j with tag j=q,p j)≤(K*weight μ W n i)*exp (-price q) := by
    have hsum:=NodeTestMass.row μ W hw par href n i (fun j=>decide (tag j=q))
    simp only [decide_eq_true_eq] at hsum
    have he : (∑ j with tag j=q,p j)=μ.real ((W n ⁻¹' {i})∩{x|tag (W (n+1) x)=q}) := by
      rw [←hsum];simp only [p,←sum_filter];apply Finset.sum_congr _ (fun _ _=>rfl);ext j;simp [and_comm]
    exact he.le.trans ((h q).trans_eq (by ring))
  have H:=ConditionalPowers.three_charges p tag price hh
  have he : (∑ j,p j*exp (price (tag j)))=∑ j with par n j=i,weight μ W (n+1) j*exp (price (tag j)) := by
    rw [sum_filter];apply sum_congr rfl;intro j _;by_cases e:par n j=i <;> simp [p,e]
  rw [←he];exact H.trans_eq (by ring)

theorem prescribed (μ:Measure X) [IsProbabilityMeasure μ] (W:∀ n,X→V n) (hw:∀ n,Measurable (W n))
    (par:∀ n,V (n+1)→V n) (href:∀ n x,par n (W (n+1) x)=W n x)
    (tag:C→∀ n,V n→V (n+1)→Fin 3) (cell:X→C) (N:ℕ) (price:Fin 3→ℝ) (K b:ℝ) (hK:0≤K)
    (hrow:∀ c n,n<N → ∀ i q,μ.real ((W n ⁻¹' {i})∩{x|tag c n i (W (n+1) x)=q})≤
      K*exp (-price q)*weight μ W n i) :
    μ.real {x | b≤∑ n∈range N, price (tag (cell x) n (W n x) (W (n+1) x))}≤
      (Fintype.card C:ℝ)*((3*K)^N*exp (-b)) := by
  let E:=fun c:C=>{x | b≤∑ n∈range N, price (tag c n (W n x) (W (n+1) x))}
  have hc (c:C) : μ.real (E c)≤(3*K)^N*exp (-b):=
    StoppedHistoryTests.tail μ W hw par href (fun n i j=>price (tag c n i j)) N (3*K) b (by positivity)
      (fun n hn i=>row_budget μ W hw par href n i (tag c n i) price K (hrow c n hn i))
  have hsub : {x | b≤∑ n∈range N, price (tag (cell x) n (W n x) (W (n+1) x))}⊆⋃ c,E c :=
    fun x hx=>Set.mem_iUnion.mpr ⟨cell x,hx⟩
  refine (measureReal_mono (μ:=μ) hsub (measure_ne_top _ _)).trans ?_
  have he : (⋃ c,E c)=⋃ c∈Finset.univ,E c := by simp
  rw [he]
  exact (measureReal_biUnion_finset_le Finset.univ E).trans ((sum_le_sum (fun c _=>hc c)).trans_eq (by simp))
#print axioms prescribed
end ConditionalPowers.ActualCellCharge
