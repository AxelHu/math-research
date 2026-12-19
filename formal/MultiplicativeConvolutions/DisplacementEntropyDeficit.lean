import MultiplicativeConvolutions.FiniteEntropyRefinement

/-! Revealing a finer projected label subtracts its conditional
entropy, up to the ambiguity already permitted by the fine label. -/
noncomputable section
namespace MultiplicativeConvolutions.DisplacementEntropyDeficit

open MultiplicativeConvolutions.FiniteEntropyChain
open MultiplicativeConvolutions.FiniteEntropyConditioning
open MultiplicativeConvolutions.FiniteEntropyRefinement
open scoped Classical BigOperators

variable {C F O : Type*} [Fintype C] [Fintype F] [Fintype O]

theorem conditional_entropy_subtract_overlap (j : C→F→O→ℝ) (hJ : ∀ c f o,0≤j c f o) :
    conditionalEntropy (fun co : C×O=>fun f=>j co.1 f co.2)=
      conditionalEntropy (fun c f=>marginal (j c) f)-
      conditionalEntropy (fun c o=>column (j c) o)+
      conditionalEntropy (fun cf : C×F=>fun o=>j cf.1 cf.2 o) := by
  have h₁ := conditionalEntropy_chain j hJ
  have h₂ := conditionalEntropy_chain (fun c o f=>j c f o) (fun c o f=>hJ c f o)
  have hFlip : conditionalEntropy (fun c (fo : F×O)=>j c fo.1 fo.2)=
      conditionalEntropy (fun c (of' : O×F)=>j c of'.2 of'.1) := by
    unfold conditionalEntropy
    apply Finset.sum_congr rfl
    intro c _
    have hM : marginal (fun c (fo : F×O)=>j c fo.1 fo.2) c=
        marginal (fun c (of' : O×F)=>j c of'.2 of'.1) c := by
      unfold marginal
      rw [Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_comm]
    rw [hM]
    congr 1
    unfold entropy FiniteEntropyChain.cond
    rw [hM,Fintype.sum_prod_type,Fintype.sum_prod_type,Finset.sum_comm]
  rw [hFlip] at h₁
  have hCols : (fun c o=>marginal (fun o f=>j c f o) o)=(fun c o=>column (j c) o) := rfl
  rw [hCols] at h₂
  linarith only [h₁,h₂]

theorem conditional_entropy_deficit (j : C→F→O→ℝ) (hJ : ∀ c f o,0≤j c f o)
    (T E L : ℝ)
    (hF : conditionalEntropy (fun c f=>marginal (j c) f)≤T)
    (hO : L≤conditionalEntropy (fun c o=>column (j c) o))
    (hE : conditionalEntropy (fun cf : C×F=>fun o=>j cf.1 cf.2 o)≤E) :
    conditionalEntropy (fun co : C×O=>fun f=>j co.1 f co.2)≤T-L+E := by
  rw [conditional_entropy_subtract_overlap j hJ]
  linarith only [hF,hO,hE]

end MultiplicativeConvolutions.DisplacementEntropyDeficit
