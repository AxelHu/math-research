import MultiplicativeConvolutions.CalendarInhomogeneousTails
import MultiplicativeConvolutions.IndependentCalendarPosterior

/-! For any fixed realized calendar and a calendar-determined vector of
finite prefix cuts, the whole posterior splits exactly into remaining path
and consumed letters. The tail calendar is reindexed arm by arm. -/
noncomputable section
namespace MultiplicativeConvolutions.CalendarStoppedPosteriorSplit

open Set MeasureTheory ProbabilityTheory
open MultiplicativeConvolutions.CalendarInhomogeneousTails
open MultiplicativeConvolutions.IndependentCalendarPosterior
open MultiplicativeConvolutions.FiniteCalendarFiberKernel
open scoped Classical ENNReal

variable {I X L : Type*} [MeasurableSpace X]

def cutIndexEquiv (n : I→ℕ) : (Σ i,Fin (n i))⊕(I×ℕ) ≃ I×ℕ where
  toFun := Sum.elim (fun p=>(p.1,p.2.val)) (fun p=>(p.1,n p.1+p.2))
  invFun p := if h : p.2 < n p.1 then Sum.inl ⟨p.1,⟨p.2,h⟩⟩ else Sum.inr (p.1,p.2-n p.1)
  left_inv := by
    rintro (⟨i,k⟩|⟨i,k⟩)
    · simp only [Sum.elim_inl,dif_pos k.isLt]
    · simp only [Sum.elim_inr,dif_neg (by omega : ¬n i+k<n i),Nat.add_sub_cancel_left]
  right_inv := by
    rintro ⟨i,k⟩
    change Sum.elim (fun p : Σ i,Fin (n i)=>(p.1,p.2.val)) (fun p : I×ℕ=>(p.1,n p.1+p.2))
      (if h : k<n i then Sum.inl (⟨i,⟨k,h⟩⟩ : Σ i,Fin (n i)) else Sum.inr (i,k-n i)) = (i,k)
    split
    · rfl
    · rename_i h
      change (i,n i+(k-n i))=(i,k)
      congr 1
      omega

def prefixView (n : I→ℕ) (x : I×ℕ→X) (p : Σ i,Fin (n i)) := x (p.1,p.2.val)
def tailView (n : I→ℕ) (x : I×ℕ→X) (p : I×ℕ) := x (p.1,n p.1+p.2)

theorem measurable_prefixView (n : I→ℕ) :
    Measurable (prefixView n : (I×ℕ→X)→(Σ i,Fin (n i))→X) :=
  measurable_pi_lambda _ fun p=>measurable_pi_apply (p.1,p.2.val)

theorem measurable_tailView (n : I→ℕ) :
    Measurable (tailView n : (I×ℕ→X)→(I×ℕ→X)) :=
  measurable_pi_lambda _ fun p=>measurable_pi_apply (p.1,n p.1+p.2)

theorem split_all_arms (μ : (I×ℕ)→Measure X) [∀ j,IsProbabilityMeasure (μ j)] (n : I→ℕ) :
    (Measure.infinitePi μ).map (fun x=>(prefixView n x,tailView n x)) =
      (Measure.infinitePi (fun p : Σ i,Fin (n i)=>μ (p.1,p.2.val))).prod
        (Measure.infinitePi (fun p : I×ℕ=>μ (p.1,n p.1+p.2))) := by
  let e := cutIndexEquiv n
  let E := MeasurableEquiv.piCongrLeft (fun _ : I×ℕ=>X) e
  let S := MeasurableEquiv.sumPiEquivProdPi (fun _ : (Σ i,Fin (n i))⊕(I×ℕ)=>X)
  have hE : (Measure.infinitePi (fun i=>μ (e i))).map E=Measure.infinitePi μ :=
    Measure.infinitePi_map_piCongrLeft μ e
  have hS : ((Measure.infinitePi (fun p : Σ i,Fin (n i)=>μ (p.1,p.2.val))).prod
      (Measure.infinitePi (fun p : I×ℕ=>μ (p.1,n p.1+p.2)))).map S.symm =
        Measure.infinitePi (fun i=>μ (e i)) := product_join (fun i=>μ (e i))
  have hMap : (fun x : I×ℕ→X=>(prefixView n x,tailView n x))=S ∘ E.symm := by
    funext x
    rfl
  rw [hMap,←Measure.map_map S.measurable E.symm.measurable,←hE,E.map_symm_map,←hS,S.map_map_symm]

theorem stopped_posterior_split [MeasurableSpace L] [MeasurableSingletonClass X]
    [MeasurableSingletonClass L] [Fintype X] [Fintype L]
    (μ : I→Measure X) [∀ i, IsProbabilityMeasure (μ i)] (g : I→X→L)
    (n : ((I×ℕ)→L)→I→ℕ) (c : (I×ℕ)→L) :
    (productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) c).map
      (fun x=>(prefixView (n c) x,tailView (n c) x)) =
      (Measure.infinitePi (fun p : Σ i,Fin (n c i)=>
        atomKernel (μ p.1) (g p.1) (c (p.1,p.2.val)))).prod
        (productPosterior (fun p : I×ℕ=>μ p.1) (fun p=>g p.1) (tailView (n c) c)) := by
  exact split_all_arms (fun p=>atomKernel (μ p.1) (g p.1) (c p)) (n c)

end MultiplicativeConvolutions.CalendarStoppedPosteriorSplit
