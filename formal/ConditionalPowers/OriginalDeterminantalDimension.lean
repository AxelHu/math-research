import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic
noncomputable section
open Set Function
open scoped ENNReal BigOperators
namespace ConditionalPowers.OriginalDeterminantalDimension
variable {ι E:Type*} [Fintype ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
attribute [local instance] Classical.propDecidable
def rowRank (a:ι→E):ℕ:=Module.finrank ℝ (Submodule.span ℝ (range a))
abbrev Data (J:Set ι) (E:Type*) := (J→E)×((Jᶜ:Set ι)→J→ℝ)
def chart (J:Set ι) (p:Data J E) (i:ι):E:=
  if h:i∈J then p.1 ⟨i,h⟩ else ∑ j:J,p.2 ⟨i,h⟩ j • p.1 j
theorem smooth (J:Set ι):ContDiff ℝ 1 (chart (E:=E) J):=by
  apply contDiff_pi.mpr; intro i
  by_cases h:i∈J
  · simp only [chart,dif_pos h];fun_prop
  · simp only [chart,dif_neg h];fun_prop
theorem parameterize (a:ι→E):∃ J:Set ι,Fintype.card J=rowRank a ∧ a∈range (chart (E:=E) J):=by
  classical
  obtain ⟨J,_,_,sp,li⟩:=exists_linearIndepOn_extension (linearIndepOn_empty ℝ a) (empty_subset (univ:Set ι))
  let rows:=fun j:J=>a j
  have span:Submodule.span ℝ (range rows)=Submodule.span ℝ (range a):=by
    apply le_antisymm
    · exact Submodule.span_mono (by rintro _ ⟨i,rfl⟩;exact ⟨i.val,rfl⟩)
    · apply Submodule.span_le.mpr
      rw [image_univ, image_eq_range a J] at sp
      exact sp
  have inrange (i:(Jᶜ:Set ι)):a i∈Submodule.span ℝ (range rows):=by rw [span];exact Submodule.subset_span ⟨i.val,rfl⟩
  choose c hc using fun i=>(Submodule.mem_span_range_iff_exists_fun ℝ).mp (inrange i)
  refine ⟨J,?_,⟨(rows,c),?_⟩⟩
  · change _=Module.finrank ℝ (Submodule.span ℝ (range a))
    rw [←span,finrank_span_eq_card li]
  · funext i;by_cases h:i∈J
    · simp [chart,h,rows]
    · exact (dif_neg h).trans (hc ⟨i,h⟩)
/-- Genuine Hausdorff codimension for the row-rank locus. Pivot sets are
finite and arise from an independent subfamily of the actual rows. Every
remaining row is a linear combination. No regular-stratum assumption and
no choice of a continuous basis on the bad set are needed. -/
theorem bound [FiniteDimensional ℝ E] (u:ℕ) (hn:u≤Fintype.card ι) (hv:u≤Module.finrank ℝ E):
    dimH {a:ι→E | rowRank a≤u} ≤ ((Fintype.card ι*Module.finrank ℝ E-(Fintype.card ι-u)*(Module.finrank ℝ E-u):ℕ):ℝ≥0∞):=by
  classical
  let P:={J:Set ι // Fintype.card J≤u}
  have cover:{a:ι→E | rowRank a≤u}⊆⋃ j:P,range (chart (E:=E) j.val):=by
    intro a ha;obtain ⟨J,eq,hJ⟩:=parameterize a
    exact mem_iUnion.mpr ⟨⟨J,eq ▸ ha⟩,hJ⟩
  refine (dimH_mono cover).trans ?_
  rw [dimH_iUnion]; apply iSup_le; intro j
  apply (smooth (E:=E) j.val).dimH_range_le.trans
  change ((Module.finrank ℝ ((j.val→E)×(((j.val)ᶜ:Set ι)→j.val→ℝ)):ℕ):ℝ≥0∞) ≤ _
  rw [Module.finrank_prod,Module.finrank_pi_fintype,Module.finrank_pi_fintype]
  simp only [Module.finrank_pi,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_compl_set]
  apply Nat.cast_le.mpr
  let r:=Fintype.card j.val
  let n:=Fintype.card ι
  let v:=Module.finrank ℝ E
  have ru:r≤u:=j.property
  have rn:r≤n:=ru.trans hn
  have rv:r≤v:=ru.trans hv
  have h₁:n-r+r=n:=Nat.sub_add_cancel rn
  have h₂:v-r+r=v:=Nat.sub_add_cancel rv
  have eq:r*v+(n-r)*r+(n-r)*(v-r)=n*v:=by
    calc
      _ = r*v+(n-r)*(v-r+r) := by ring
      _ = (n-r+r)*v := by rw [h₂];ring
      _ = n*v := by rw [h₁]
  have h:(n-u)*(v-u)≤(n-r)*(v-r):=Nat.mul_le_mul (Nat.sub_le_sub_left ru _) (Nat.sub_le_sub_left ru _)
  change r*v+(n-r)*r≤n*v-(n-u)*(v-u)
  omega
#print axioms parameterize
#print axioms bound
end ConditionalPowers.OriginalDeterminantalDimension
