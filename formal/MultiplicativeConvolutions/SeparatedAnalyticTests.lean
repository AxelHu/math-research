import MultiplicativeConvolutions.FiniteAnalyticFamilySublevel
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Finite separated sums of a continuous parameter coefficient times a real
analytic function on Ω form an algebra. Consequently determinant tests
depending on a varying plane constitute a single compact analytic family
without choosing a minor or a basis separately at each plane. -/
noncomputable section
namespace MultiplicativeConvolutions.SeparatedAnalyticTests
open Set Finset
open scoped Classical BigOperators
variable {P X : Type*} [TopologicalSpace P] [NormedAddCommGroup X] [NormedSpace ℝ X] (Ω : Set X)

def Sep (f : P→X→ℝ) : Prop := ∃ (J : Type) (_ : Fintype J) (c : J→P→ℝ) (g : J→X→ℝ),
  (∀ j,Continuous (c j)) ∧ (∀ j,AnalyticOnNhd ℝ (g j) Ω) ∧ ∀ p x,f p x=∑ j,c j p*g j x

theorem atom (c : P→ℝ) (hc : Continuous c) (g : X→ℝ) (hg : AnalyticOnNhd ℝ g Ω) :
    Sep Ω (fun p x=>c p*g x) := by
  exact ⟨Unit,inferInstance,fun _=>c,fun _=>g,fun _=>hc,fun _=>hg,fun _ _=>by simp⟩

theorem constTest (t : ℝ) : Sep Ω (fun (_ : P) (_ : X)=>t) := by
  simpa only [mul_one] using atom Ω (fun _ : P=>t) continuous_const (fun _ : X=>1) analyticOnNhd_const

theorem of_analytic (f : X→ℝ) (hf : AnalyticOnNhd ℝ f Ω) : Sep Ω (fun _ : P=>f) := by
  simpa only [one_mul] using atom Ω (fun _ : P=>(1:ℝ)) continuous_const f hf

theorem of_continuous (f : P→ℝ) (hf : Continuous f) : Sep Ω (fun p (_ : X)=>f p) := by
  simpa only [mul_one] using atom Ω f hf (fun _ : X=>(1:ℝ)) analyticOnNhd_const

theorem plus {f h : P→X→ℝ} (hf : Sep Ω f) (hh : Sep Ω h) : Sep Ω (fun p x=>f p x+h p x) := by
  obtain ⟨J,iJ,c,g,hc,hg,hf⟩ := hf
  obtain ⟨K,iK,b,w,hb,hw,hh⟩ := hh
  refine ⟨J⊕K,inferInstance,Sum.elim c b,Sum.elim g w,?_,?_,?_⟩
  · rintro (j|k);exact hc j;exact hb k
  · rintro (j|k);exact hg j;exact hw k
  · intro p x
    change f p x+h p x=_
    rw [hf,hh,Fintype.sum_sum_type];rfl

theorem times {f h : P→X→ℝ} (hf : Sep Ω f) (hh : Sep Ω h) : Sep Ω (fun p x=>f p x*h p x) := by
  obtain ⟨J,iJ,c,g,hc,hg,hf⟩ := hf
  obtain ⟨K,iK,b,w,hb,hw,hh⟩ := hh
  refine ⟨J×K,inferInstance,fun jk p=>c jk.1 p*b jk.2 p,fun jk x=>g jk.1 x*w jk.2 x,
    fun jk=>(hc jk.1).mul (hb jk.2),fun jk=>(hg jk.1).mul (hw jk.2),?_⟩
  intro p x
  change f p x*h p x=_
  rw [hf,hh,Finset.sum_mul_sum,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun j _=>Finset.sum_congr rfl (fun k _=>by ring))

theorem sums {ι : Type*} (s : Finset ι) (f : ι→P→X→ℝ) (h : ∀ i∈s,Sep Ω (f i)) :
    Sep Ω (fun p x=>∑ i∈s,f i p x) := by
  induction s using Finset.induction_on with
  | empty => simpa using constTest (P:=P) Ω 0
  | @insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using plus Ω (h i (by simp)) (ih (fun j hj=>h j (by simp [hj])))

theorem prods {ι : Type*} (s : Finset ι) (f : ι→P→X→ℝ) (h : ∀ i∈s,Sep Ω (f i)) :
    Sep Ω (fun p x=>∏ i∈s,f i p x) := by
  induction s using Finset.induction_on with
  | empty => simpa using constTest (P:=P) Ω 1
  | @insert i s hi ih =>
    simpa only [Finset.prod_insert hi] using times Ω (h i (by simp)) (ih (fun j hj=>h j (by simp [hj])))

end MultiplicativeConvolutions.SeparatedAnalyticTests
