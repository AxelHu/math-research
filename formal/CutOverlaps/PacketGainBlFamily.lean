import CutOverlaps.PacketGainBlSelect

/-! Only the number of candidates is charged. There is no
dependence on the law of a candidate and no need for it
to be supported on the entire finite list. -/

noncomputable section
open Set Metric CutOverlaps MobiusOverlaps.Cuts
namespace DistinctPressure.PacketGain.Localization
open Components Pressure Pressure.Interval

variable {σ : Type*} [Fintype σ] [Nonempty σ] {G : Generators σ}
    {r ε : ℝ} {k : ℕ}

open Extend Phase
variable {v j l : ℕ} {a b : ℝ} {C : Charts r}

open scoped Classical
variable {I : Type*} [Fintype I]

theorem family (E : Extend G r) (h : Rates C v j k l a b) (U : I → Piece G) :
    ∃ S : Finset ℝ, S.card ≤ Fintype.card I ^ 2 * (C.centers.card * (2^C.steps*l)) ∧
      ∀ H : Piece G, Short H (2^C.steps*l) (period v) →
        Outside S (period v) (H.act 0) → ∀ i m, Pair (U i) (U m) H j a b := by
  choose Z size pair using fun p : I × I => select E h (U p.1) (U p.2)
  refine ⟨Finset.univ.biUnion Z,?_,?_⟩
  · exact Finset.card_biUnion_le.trans ((Finset.sum_le_sum
      (fun y _ => size y)).trans_eq (by simp [Fintype.card_prod,sq]))
  intro H short good i m
  apply pair (i,m) H short
  exact fun z hz => good z (Finset.mem_biUnion.mpr ⟨(i,m),Finset.mem_univ _,hz⟩)

end DistinctPressure.PacketGain.Localization
