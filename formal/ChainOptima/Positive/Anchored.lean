import ChainOptima.Positive.Contacts
import ChainOptima.Positive.Spanning

/-! One common finite set for all optimal cores whose optimizing
chain also wins at a fixed nonzero parameter on the same region. -/

noncomputable section
namespace ChainOptima.Positive.Family

open SharpChain SharpChain.Sample MeasureTheory Module
open scoped Classical

variable {E α : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace α] [MeasurableSingletonClass α] [PartialOrder α]
    (C : Family E α) {g : E →ₗ[ℝ] ℝ}

theorem anchored (hd : finrank ℝ E ≤ 3) (hg : C.upper g) {p : E}
    (hp : p ∈ C.region g) (hne : p ≠ 0) :
    ∃ F : Finset α, ∀ q ∈ C.region g, ∀ T, BestChain (C.law p) T →
      BestChain (C.law q) T → positiveCore (atom (C.law q)) T ⊆ F := by
  let Z := profiles (C.region g) p
  have hfin : Z.Finite := finite_profiles hd hne _
  letI := hfin.fintype
  have hsub (S : Z) : (S : Set E) ⊆ C.region g := by
    obtain ⟨f,_,he⟩ := S.2
    rw [he]
    exact fun _ hx => hx.1
  choose A ha using (fun S : Z => C.common_support hg (hsub S))
  refine ⟨Finset.univ.biUnion A,?_⟩
  intro q hq T ht hu x hx
  let f := C.cost T - g
  have hf : Contact (C.region g) p f := by
    constructor
    · exact sub_eq_zero.mpr (((C.best_iff hp.1).mp ht).2.trans hp.2)
    intro z hz
    exact sub_nonneg.mpr (hz.2.symm.trans_le (C.cost_upper ht.1 z hz.1))
  let S : Z := ⟨zeros (C.region g) f, f,hf,rfl⟩
  have hb (z : E) (hz : z ∈ (S : Set E)) : BestChain (C.law z) T := by
    exact (C.best_iff hz.1.1).mpr ⟨ht.1,(sub_eq_zero.mp hz.2).trans hz.1.2.symm⟩
  have hq' : q ∈ (S : Set E) :=
    ⟨hq,sub_eq_zero.mpr (((C.best_iff hq.1).mp hu).2.trans hq.2)⟩
  exact Finset.mem_biUnion.mpr ⟨S,Finset.mem_univ _,ha S T ht.1 hb q hq' hx⟩

end ChainOptima.Positive.Family
