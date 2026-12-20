import TangentChains.SharpMargins
import TangentChains.StableSublist

/-! Universal dimension lower bounds for a first failure. The same
bounds hold for actual laws and can be tested on a single countable
order. The cones of SharpTest attain both bounds simultaneously. -/

noncomputable section
namespace TangentChains.Reduction

open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {K : Set E} {n : ℕ}

theorem domination_universal [Finite ι] (hc : ConeHyp K)
    (hn : Module.finrank ℝ E ≤ n + 2) (ht : DominationFor K (Fin n)) :
    DominationFor K ι := by
  apply domination_cutoff hc
  intro F R hm hr
  letI : Nonempty (Fin (Module.finrank ℝ E - 2)) := ⟨(hm 0 hc.zero).2.choose⟩
  have hle : Fintype.card (Fin (Module.finrank ℝ E - 2)) ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin,Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  exact ht _ _ (maximum_surjection hm (Function.invFun_surjective e.injective)) hr

theorem stable_universal [Finite ι] (hc : ConeHyp K)
    (hn : Module.finrank ℝ E ≤ n + 2) (ht : StableFor K (Fin n)) :
    StableFor K ι := by
  apply stable_cutoff hc
  intro F R hm hr
  letI : Nonempty (Fin (Module.finrank ℝ E - 2)) := ⟨(hm 0 hc.zero).2.choose⟩
  have hle : Fintype.card (Fin (Module.finrank ℝ E - 2)) ≤ Fintype.card (Fin n) := by
    rw [Fintype.card_fin,Fintype.card_fin]
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hle
  exact ht _ _ (maximum_surjection hm (Function.invFun_surjective e.injective)) hr

theorem domination_dimension (hc : ConeHyp K)
    (h : DominationFor K (Fin (n - 1))) (h' : ¬DominationFor K (Fin n)) :
    n + 2 ≤ Module.finrank ℝ E := by
  by_contra! hd
  exact h' (domination_universal hc (by omega) h)

theorem stable_dimension (hc : ConeHyp K)
    (h : StableFor K (Fin (n - 1))) (h' : ¬StableFor K (Fin n)) :
    n + 2 ≤ Module.finrank ℝ E := by
  by_contra! hd
  exact h' (stable_universal hc (by omega) h)

theorem margin_dimension (hc : ConeHyp K) (hk : Submodule.span ℝ K = ⊤)
    (h : ThinMargins K (Fin (n - 1))) (h' : ¬AllMargins K (Fin n)) :
    n + 2 ≤ Module.finrank ℝ E :=
  domination_dimension hc ((domination_iff_thin hc hk).mpr h)
    ((domination_iff_all hc hk).not.mpr h')

theorem covered_dimension (hc : ConeHyp K) (hk : Submodule.span ℝ K = ⊤)
    (h : OnOneOrder K (Fin (n - 1))) (h' : ¬AllCovered K (Fin n)) :
    n + 2 ≤ Module.finrank ℝ E :=
  stable_dimension hc ((stable_iff_one_order hc hk).mpr h)
    ((stable_iff_all hc hk).not.mpr h')

end TangentChains.Reduction
