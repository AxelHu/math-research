import ResonantClocks.LabelSubmodular

/-! A least minimizing invariant subspace, with respect to inclusion.
The entire countable family witnessing all finite partitions is fixed
before the linear map or the cost of any observation is chosen. -/
noncomputable section
namespace ResonantClocks.LabelTests
open Module

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y] [FiniteDimensional ℝ Y]
    {H : Set (Y →ₗ[ℝ] Y)} {h : Submodule ℝ Y → ℝ}
    {Z : Type*} [AddCommGroup Z] [Module ℝ Z]

omit [FiniteDimensional ℝ Y] in
theorem submodular.add {f g : Submodule ℝ Y → ℝ}
    (hf : submodular H f) (hg : submodular H g) :
    submodular H (fun V => f V + g V) := by
  intro U V hu hv
  linarith only [hf U V hu hv,hg U V hu hv]

theorem rank_submodular (H : Set (Y →ₗ[ℝ] Y)) (L : Y →ₗ[ℝ] Z) :
    submodular H (fun V => (finrank ℝ (V.map L) : ℝ)) := by
  intro U V _ _
  have he := Submodule.finrank_sup_add_finrank_inf_eq (U.map L) (V.map L)
  have hi := Submodule.finrank_mono (Submodule.map_inf_le (p := U) (q := V) L)
  dsimp only
  rw [Submodule.map_sup]
  norm_cast
  omega

def leastKernel (H : Set (Y →ₗ[ℝ] Y)) (f : Submodule ℝ Y → ℝ)
    (d : ℝ) (U : Submodule ℝ Y) : Prop :=
  Stable H U ∧ f U = d ∧ ∀ V, Stable H V → f V = d → U ≤ V

theorem least_exists {f : Submodule ℝ Y → ℝ} {d : ℝ}
    (hs : submodular H f) (ha : attains H f d) :
    ∃! U, leastKernel H f d U := by
  let S := {n : ℕ | ∃ U, Stable H U ∧ f U = d ∧ finrank ℝ U = n}
  obtain ⟨⟨V,hV,he⟩,hl⟩ := ha
  have hn : S.Nonempty := ⟨_,V,hV,he,rfl⟩
  obtain ⟨U,hU,hu,hmin⟩ := Nat.sInf_mem hn
  have hc : leastKernel H f d U := by
    refine ⟨hU,hu,?_⟩
    intro W hw h
    have hI := stable_inf H hU hw
    have hS := stable_sup H hU hw
    have hi : f (U ⊓ W) = d := by
      linarith only [hl _ hI,hl _ hS,hs U W hU hw,hu,h]
    have hdim : finrank ℝ U ≤ finrank ℝ ↥(U ⊓ W) := by
      rw [hmin]
      exact Nat.sInf_le (show finrank ℝ ↥(U ⊓ W) ∈ S from ⟨_,hI,hi,rfl⟩)
    have eq : U ⊓ W = U := Submodule.eq_of_le_of_finrank_eq inf_le_left
      (le_antisymm (Submodule.finrank_mono inf_le_left) hdim)
    exact inf_eq_left.mp eq
  exact ⟨U,hc,fun W hW => le_antisymm (hW.2.2 _ hc.1 hc.2.1) (hc.2.2 _ hW.1 hW.2.1)⟩

omit [FiniteDimensional ℝ Y] in
theorem least_in_list {S : Set (Submodule ℝ Y)} (hS : ∀ V ∈ S, Stable H V)
    (hr : ∀ V, Stable H V → ∃ U ∈ S, U ≤ V ∧ h U = h V)
    {r : Submodule ℝ Y → ℝ} (hm : Monotone r) {d : ℝ} {U : Submodule ℝ Y}
    (ha : attains H (fun V => r V + h V) d)
    (hc : leastKernel H (fun V => r V + h V) d U) : U ∈ S := by
  obtain ⟨W,hw,hwu,he⟩ := hr U hc.1
  have hl : r W + h W = d :=
    le_antisymm ((add_le_add (hm hwu) he.le).trans_eq hc.2.1) (ha.2 W (hS W hw))
  exact (le_antisymm hwu (hc.2.2 W (hS W hw) hl)) ▸ hw

end ResonantClocks.LabelTests
