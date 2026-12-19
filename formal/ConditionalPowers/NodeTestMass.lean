import ConditionalPowers.RealStopTree
import ConditionalPowers.HistoryConcentration
import Mathlib.Tactic
noncomputable section
open MeasureTheory Set Real Finset
open scoped Classical
namespace ConditionalPowers.NodeTestMass
open RealStopTree HistoryConcentration
variable {X:Type*} [MeasurableSpace X] {V:ℕ→Type*}
 [∀ n,Fintype (V n)] [∀ n,MeasurableSpace (V n)] [∀ n,MeasurableSingletonClass (V n)]

theorem row (μ:Measure X) [IsFiniteMeasure μ] (W:∀ n,X→V n) (hm:∀ n,Measurable (W n))
    (par:∀ n,V (n+1)→V n) (href:∀ n x,par n (W (n+1) x)=W n x) (n:ℕ)
    (i:V n) (test:V (n+1)→Bool) :
    (∑ j∈(univ.filter (fun j=>par n j=i)).filter (fun j=>test j),weight μ W (n+1) j)=
      μ.real ((W n ⁻¹' {i})∩{x|test (W (n+1) x)=true}) := by
  classical
  let S:Finset (V (n+1)):=(univ.filter (fun j=>par n j=i)).filter (fun j=>test j)
  have he:W (n+1) ⁻¹' (S:Set _)=(W n ⁻¹' {i})∩{x|test (W (n+1) x)=true} := by
    ext x
    change W (n+1) x∈S ↔ W n x=i ∧ test (W (n+1) x)=true
    simp [S,href]
  exact (sum_measureReal_preimage_singleton (μ:=μ) S (fun _ _=>hm _ (measurableSet_singleton _))).trans (congrArg μ.real he)

theorem binary (μ:Measure X) [IsFiniteMeasure μ] (W:∀ n,X→V n) (hm:∀ n,Measurable (W n))
    (par:∀ n,V (n+1)→V n) (href:∀ n x,par n (W (n+1) x)=W n x) (n:ℕ)
    (i:V n) (test:V (n+1)→Bool) (t q:ℝ) (ht:0≤t)
    (h:μ.real ((W n ⁻¹' {i})∩{x|test (W (n+1) x)=true})≤q*weight μ W n i) :
    (∑ j with par n j=i,weight μ W (n+1) j*exp (t*bit (test j)))≤
      (1+q*(exp t-1))*weight μ W n i := by
  classical
  let S:=univ.filter (fun j=>par n j=i)
  have he (j:V (n+1)) : weight μ W (n+1) j*exp (t*bit (test j))=
      weight μ W (n+1) j+(if test j then weight μ W (n+1) j else 0)*(exp t-1) := by
    cases test j
    · simp [bit]
    · simp [bit];ring
  simp_rw [he]
  rw [sum_add_distrib,←sum_mul,←sum_filter,row μ W hm par href,fiber_sum μ W hm par href]
  calc
    _ ≤ weight μ W n i+q*weight μ W n i*(exp t-1) := add_le_add le_rfl (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr (one_le_exp ht)))
    _ = _ := by ring
#print axioms binary
end ConditionalPowers.NodeTestMass
