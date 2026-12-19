import MultiplicativeConvolutions.FiniteReportEntropy
import MultiplicativeConvolutions.AffineFanoMistake

/-! The actual entropy difference of two finite-input reports is bounded
by the weighted error of any predictor of a finite refinement label. -/
noncomputable section
namespace MultiplicativeConvolutions.ReportPredictionFano
open Set
open MultiplicativeConvolutions.FiniteReportEntropy
open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyConditioning
open MultiplicativeConvolutions.AffineFanoMistake
open scoped Classical BigOperators

variable {W B A : Type*} [Fintype W] [Fintype A]

theorem report_prediction_cost (p : W→ℝ) (hp : ∀ x,0≤p x) (h1 : ∑ x,p x=1)
    (f : W→B) (g : W→A) (h : B→A) (r : ℝ) (hr : 0<r) (hr' : r<1) :
    H p (fun x=>(f x,g x))-H p f ≤ -Real.log (1-r)+
      (∑ x,if g x≠h (f x) then p x else 0)*(Real.log (Fintype.card A)-Real.log r) := by
  let T := Support f
  let v := restricted f
  let F (x : W) : T×A := (v x,g x)
  let j (u : T) (a : A) := mass p F (u,a)
  have hj (u : T) (a : A) : 0≤j u a := Finset.sum_nonneg fun x _=>hp x
  have hMarg : marginal j=mass p v := funext (pair_mass_marginal p v g)
  have hTot : ∑ u,marginal j u=1 := by rw [hMarg,mass_sum,h1]
  let φ (ua : T×A) : ℝ := if ua.2≠h ua.1.val then 1 else 0
  have hE : errorMass j (fun u=>h u.val)=∑ x,if g x≠h (f x) then p x else 0 := by
    calc
      _ = ∑ ua,mass p F ua*φ ua := by
        rw [Fintype.sum_prod_type]
        unfold errorMass
        apply Finset.sum_congr rfl
        intro u _
        apply Finset.sum_congr rfl
        intro a _
        by_cases hc : a=h u.val <;> simp [φ,hc,j]
      _ = _ := by
        rw [mass_test]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hc : g x=h (f x) <;> simp [φ,F,v,restricted,hc]
  have hFine : H p (fun x=>(f x,g x))=H p F := H_fibers _ _ _ fun x y=>by
    change (f x,g x)=(f y,g y) ↔ (v x,g x)=(v y,g y)
    simp only [Prod.mk.injEq]
    exact and_congr_left fun _=>⟨fun he=>Subtype.ext he,fun he=>congrArg (fun z : T=>z.val) he⟩
  have hChain : H p F=H p v + conditionalEntropy j := H_pair_chain p hp v g
  rw [hFine,hChain,H_restrict,add_sub_cancel_left]
  exact hE ▸ conditional_fano_affine j (fun u=>h u.val) hj hTot r hr hr'

end MultiplicativeConvolutions.ReportPredictionFano
