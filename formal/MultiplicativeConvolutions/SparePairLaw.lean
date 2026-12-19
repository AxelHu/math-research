import MultiplicativeConvolutions.ActualSpareSeriesSplit
import MultiplicativeConvolutions.ProductFibreReparameterization
import MultiplicativeConvolutions.GlobalAnalyticSublevel

/-! Replacing two equal-probability letters by a canonical letter
and a fresh fair choice preserves the original address law. The
output law then splits pointwise into the canonical code and its
actual sparse independent-coin translation. -/
noncomputable section
namespace MultiplicativeConvolutions.SparePairLaw
open Set Finset MeasureTheory MeasureTheory.Measure
open MultiplicativeConvolutions.CompactSubsystemCoding
open MultiplicativeConvolutions.BernoulliPrefixLaw
open MultiplicativeConvolutions.FairCoinFourier
open MultiplicativeConvolutions.InfiniteSparseFourier
open MultiplicativeConvolutions.ActualSparseSpectrum
open MultiplicativeConvolutions.ActualClockRescaling
open MultiplicativeConvolutions.ActualSpareSeriesSplit
open MultiplicativeConvolutions.ProductFibreReparameterization
open MultiplicativeConvolutions.GlobalAnalyticSublevel

variable {m : ℕ}

def canon (a b i : Fin m) : Fin m := if i=a ∨ i=b then a else i

def altern (a b i : Fin m) : Fin m := if i=a ∨ i=b then b else i

def swapWhenBit (a b i : Fin m) (x : Fin 2) : Fin m :=
  if x=0 then i else Equiv.swap a b i

theorem swap_equal_atoms (μ : Measure (Fin m)) (a b : Fin m) (h : μ {a}=μ {b}) :
    μ.map (Equiv.swap a b)=μ := by
  classical
  apply Measure.ext_iff_singleton.mpr
  intro j
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have E : (Equiv.swap a b) ⁻¹' {j}={Equiv.swap a b j} := by
    ext x
    change Equiv.swap a b x=j ↔ x=Equiv.swap a b j
    simpa only [Equiv.symm_swap] using
      ((Equiv.swap a b).apply_eq_iff_eq_symm_apply (x:=x) (y:=j))
  rw [E]
  by_cases hj : j=a
  · simpa [hj] using h.symm
  by_cases hk : j=b
  · simpa [hk] using h
  rw [Equiv.swap_apply_of_ne_of_ne hj hk]

theorem picked_eq_swap_oriented (a b : Fin m) (hab : a≠b) (w : ℕ→Fin m) (x : ℕ→Fin 2) :
    pickedWord (canon a b) (altern a b) w (orientBits {j | w j=b} x)=
      fun i=>swapWhenBit a b (w i) (x i) := by
  classical
  funext j
  have H (i : Fin m) (z : Fin 2) :
      (if (if i=b then Equiv.swap (0:Fin 2) 1 z else z)=0 then canon a b i else altern a b i)
        =swapWhenBit a b i z := by
    by_cases ha : i=a
    · subst i
      fin_cases z <;> simp_all [canon,altern,swapWhenBit]
    by_cases hb : i=b
    · subst i
      fin_cases z <;> simp_all [canon,altern,swapWhenBit]
    fin_cases z <;> simp [ha,hb,canon,altern,swapWhenBit,Equiv.swap_apply_of_ne_of_ne ha hb]
  by_cases hw : w j=b
  · simpa [pickedWord,orientBits,hw] using H (w j) (x j)
  · simpa [pickedWord,orientBits,hw] using H (w j) (x j)

theorem measurable_pick_pair (a b : Fin m) :
    Measurable (fun p : (ℕ→Fin m)×(ℕ→Fin 2)=>pickedWord (canon a b) (altern a b) p.1 p.2) := by
  apply measurable_pi_lambda
  intro j
  have hm : Measurable (fun p : (ℕ→Fin m)×(ℕ→Fin 2)=>(p.1 j,p.2 j)) :=
    ((measurable_pi_apply j).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd)
  exact (measurable_of_countable (fun q : Fin m×Fin 2=>
    if q.2=0 then canon a b q.1 else altern a b q.1)).comp hm

theorem pickedWord_law (μ : Measure (Fin m)) [IsProbabilityMeasure μ]
    (a b : Fin m) (hab : a≠b) (h : μ {a}=μ {b}) :
    ((law μ).prod (law fair)).map
      (fun p : (ℕ→Fin m)×(ℕ→Fin 2)=>pickedWord (canon a b) (altern a b) p.1 p.2)=law μ := by
  let F (p : (ℕ→Fin m)×(ℕ→Fin 2)) := pickedWord (canon a b) (altern a b) p.1 p.2
  let H (p : (ℕ→Fin m)×(ℕ→Fin 2)) := orientBits {i | p.1 i=b} p.2
  let T (p : (ℕ→Fin 2)×(ℕ→Fin m)) (j : ℕ) := swapWhenBit a b (p.2 j) (p.1 j)
  let P := (law μ).prod (law fair)
  have hF : Measurable F := measurable_pick_pair a b
  have hH : Measurable H := by
    apply measurable_pi_lambda
    intro j
    have hm : Measurable (fun p : (ℕ→Fin m)×(ℕ→Fin 2)=>(p.1 j,p.2 j)) :=
      ((measurable_pi_apply j).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd)
    have hh := (measurable_of_countable (fun q : Fin m×Fin 2=>
      if q.1=b then Equiv.swap (0:Fin 2) 1 q.2 else q.2)).comp hm
    convert hh using 1
    funext p
    by_cases hw : p.1 j=b <;> simp [H,orientBits,hw]
  have hT : Measurable T := by
    apply measurable_pi_lambda
    intro j
    have hm : Measurable (fun p : (ℕ→Fin 2)×(ℕ→Fin m)=>(p.1 j,p.2 j)) :=
      ((measurable_pi_apply j).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd)
    exact (measurable_of_countable (fun q : Fin 2×Fin m=>swapWhenBit a b q.2 q.1)).comp hm
  have hLawT : ((law fair).prod (law μ)).map T=law μ := by
    let L (p : (ℕ→Fin 2)×(ℕ→Fin m)) := (p.1,T p)
    have hL : Measurable L := measurable_fst.prodMk hT
    have hMap : ((law fair).prod (law μ)).map L=(law fair).prod (law μ) := by
      apply map_product_preserve_fibres _ _ _ hT
      intro w
      apply map_law_preserving_coordinates μ (fun j i=>swapWhenBit a b i (w j))
      intro j
      by_cases hj : w j=0
      · change μ.map (fun i=>swapWhenBit a b i (w j))=μ
        simp [swapWhenBit,hj]
      · change μ.map (fun i=>swapWhenBit a b i (w j))=μ
        simpa [swapWhenBit,hj] using swap_equal_atoms μ a b h
    calc
      _ = (((law fair).prod (law μ)).map L).map Prod.snd := (Measure.map_map measurable_snd hL).symm
      _ = _ := by rw [hMap,Measure.map_snd_prod,measure_univ,one_smul]
  have hHMap : P.map (fun p=>(p.1,H p))=P :=
    map_product_preserve_fibres _ _ _ hH (fun w=>orientBits_preserves {j | w j=b})
  have he : F ∘ (fun p=>(p.1,H p))= T ∘ Prod.swap := by
    funext p
    exact picked_eq_swap_oriented a b hab p.1 p.2
  calc
    P.map F = (P.map (fun p=>(p.1,H p))).map F := by rw [hHMap]
    _ = P.map (F ∘ (fun p=>(p.1,H p))) := Measure.map_map hF (measurable_fst.prodMk hH)
    _ = P.map (T ∘ Prod.swap) := by rw [he]
    _ = (P.map Prod.swap).map T := (Measure.map_map hT measurable_swap).symm
    _ = law μ := by dsimp [P]; rw [Measure.prod_swap]; exact hLawT

end MultiplicativeConvolutions.SparePairLaw
