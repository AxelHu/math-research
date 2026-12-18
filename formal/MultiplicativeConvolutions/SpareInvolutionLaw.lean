import MultiplicativeConvolutions.ActualSpareSeriesSplit
import MultiplicativeConvolutions.ProductFibreReparameterization
import MultiplicativeConvolutions.GlobalAnalyticSublevel

/-! Replacing two equal-probability letters by a canonical letter
and a fresh fair choice preserves the original address law. The
output law then splits pointwise into the canonical code and its
actual sparse independent-coin translation. -/
noncomputable section
namespace MultiplicativeConvolutions.SpareInvolutionLaw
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

def orientedCanon (τ : Equiv.Perm (Fin m)) (side : Fin m→Bool) (i : Fin m) : Fin m :=
  if side i then τ i else i

def orientedAltern (τ : Equiv.Perm (Fin m)) (side : Fin m→Bool) (i : Fin m) : Fin m :=
  if side i then i else τ i

def involuteWhenBit (τ : Equiv.Perm (Fin m)) (i : Fin m) (x : Fin 2) : Fin m :=
  if x=0 then i else τ i

theorem atom_preserving_equiv (μ : Measure (Fin m)) (τ : Equiv.Perm (Fin m))
    (h : ∀ j,μ {τ j}=μ {j}) : μ.map τ=μ := by
  classical
  apply Measure.ext_iff_singleton.mpr
  intro j
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have E : τ ⁻¹' {j}={τ.symm j} := by
    ext x
    exact τ.apply_eq_iff_eq_symm_apply
  rw [E,←h (τ.symm j),τ.apply_symm_apply]

theorem picked_eq_involute (τ : Equiv.Perm (Fin m)) (side : Fin m→Bool)
    (w : ℕ→Fin m) (x : ℕ→Fin 2) :
    pickedWord (orientedCanon τ side) (orientedAltern τ side) w (orientBits {j | side (w j)} x)=
      fun i=>involuteWhenBit τ (w i) (x i) := by
  classical
  funext j
  have H (i : Fin m) (z : Fin 2) :
      (if (if side i then Equiv.swap (0:Fin 2) 1 z else z)=0 then orientedCanon τ side i
        else orientedAltern τ side i) = involuteWhenBit τ i z := by
    by_cases hi : side i <;> fin_cases z <;>
      simp [hi,orientedCanon,orientedAltern,involuteWhenBit]
  by_cases hw : side (w j)
  · simpa [pickedWord,orientBits,hw] using H (w j) (x j)
  · simpa [pickedWord,orientBits,hw] using H (w j) (x j)

theorem measurable_pick_involution (τ : Equiv.Perm (Fin m)) (side : Fin m→Bool) :
    Measurable (fun p : (ℕ→Fin m)×(ℕ→Fin 2)=>pickedWord (orientedCanon τ side) (orientedAltern τ side) p.1 p.2) := by
  apply measurable_pi_lambda
  intro j
  have hm : Measurable (fun p : (ℕ→Fin m)×(ℕ→Fin 2)=>(p.1 j,p.2 j)) :=
    ((measurable_pi_apply j).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd)
  exact (measurable_of_countable (fun q : Fin m×Fin 2=>
    if q.2=0 then orientedCanon τ side q.1 else orientedAltern τ side q.1)).comp hm

theorem pickedWord_involution_law (μ : Measure (Fin m)) [IsProbabilityMeasure μ]
    (τ : Equiv.Perm (Fin m)) (side : Fin m→Bool) (h : ∀ j,μ {τ j}=μ {j}) :
    ((law μ).prod (law fair)).map
      (fun p : (ℕ→Fin m)×(ℕ→Fin 2)=>pickedWord (orientedCanon τ side) (orientedAltern τ side) p.1 p.2)=law μ := by
  let F (p : (ℕ→Fin m)×(ℕ→Fin 2)) := pickedWord (orientedCanon τ side) (orientedAltern τ side) p.1 p.2
  let H (p : (ℕ→Fin m)×(ℕ→Fin 2)) := orientBits {i | side (p.1 i)} p.2
  let T (p : (ℕ→Fin 2)×(ℕ→Fin m)) (j : ℕ) := involuteWhenBit τ (p.2 j) (p.1 j)
  let P := (law μ).prod (law fair)
  have hF : Measurable F := measurable_pick_involution τ side
  have hH : Measurable H := by
    apply measurable_pi_lambda
    intro j
    have hm : Measurable (fun p : (ℕ→Fin m)×(ℕ→Fin 2)=>(p.1 j,p.2 j)) :=
      ((measurable_pi_apply j).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd)
    have hh := (measurable_of_countable (fun q : Fin m×Fin 2=>
      if side q.1 then Equiv.swap (0:Fin 2) 1 q.2 else q.2)).comp hm
    convert hh using 1
    funext p
    by_cases hw : side (p.1 j) <;> simp [H,orientBits,hw]
  have hT : Measurable T := by
    apply measurable_pi_lambda
    intro j
    have hm : Measurable (fun p : (ℕ→Fin 2)×(ℕ→Fin m)=>(p.1 j,p.2 j)) :=
      ((measurable_pi_apply j).comp measurable_fst).prodMk ((measurable_pi_apply j).comp measurable_snd)
    exact (measurable_of_countable (fun q : Fin 2×Fin m=>involuteWhenBit τ q.2 q.1)).comp hm
  have hLawT : ((law fair).prod (law μ)).map T=law μ := by
    let L (p : (ℕ→Fin 2)×(ℕ→Fin m)) := (p.1,T p)
    have hL : Measurable L := measurable_fst.prodMk hT
    have hMap : ((law fair).prod (law μ)).map L=(law fair).prod (law μ) := by
      apply map_product_preserve_fibres _ _ _ hT
      intro w
      apply map_law_preserving_coordinates μ (fun j i=>involuteWhenBit τ i (w j))
      intro j
      by_cases hj : w j=0
      · change μ.map (fun i=>involuteWhenBit τ i (w j))=μ
        simp [involuteWhenBit,hj]
      · change μ.map (fun i=>involuteWhenBit τ i (w j))=μ
        simpa [involuteWhenBit,hj] using atom_preserving_equiv μ τ h
    calc
      _ = (((law fair).prod (law μ)).map L).map Prod.snd := (Measure.map_map measurable_snd hL).symm
      _ = _ := by rw [hMap,Measure.map_snd_prod,measure_univ,one_smul]
  have hHMap : P.map (fun p=>(p.1,H p))=P :=
    map_product_preserve_fibres _ _ _ hH (fun w=>orientBits_preserves {j | side (w j)})
  have he : F ∘ (fun p=>(p.1,H p))= T ∘ Prod.swap := by
    funext p
    exact picked_eq_involute τ side p.1 p.2
  calc
    P.map F = (P.map (fun p=>(p.1,H p))).map F := by rw [hHMap]
    _ = P.map (F ∘ (fun p=>(p.1,H p))) := Measure.map_map hF (measurable_fst.prodMk hH)
    _ = P.map (T ∘ Prod.swap) := by rw [he]
    _ = (P.map Prod.swap).map T := (Measure.map_map hT measurable_swap).symm
    _ = law μ := by dsimp [P]; rw [Measure.prod_swap]; exact hLawT

end MultiplicativeConvolutions.SpareInvolutionLaw
