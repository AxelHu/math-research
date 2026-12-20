import TangentChains.FiniteAgreement
import ChainOptima.Positive.Dimensions

/-! Exact fixed-set equivalence between finite margins and uniform
comparison of deficits, then the model conclusion for every L > 1. -/

noncomputable section
namespace TangentChains

open ChainOptima.Positive MeasureTheory SharpChain SharpChain.Sample
open scoped Classical

variable {α : Type*} [MeasurableSpace α] [PartialOrder α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ] {L : ℝ}

omit [PartialOrder α] in
theorem truncate_cost (T F : Finset α) :
    μ.real (↑(T ∩ F : Finset α) : Set α)ᶜ =
      μ.real (T : Set α)ᶜ + μ.real (↑(T \ F : Finset α) : Set α) := by
  have ha : (T : Set α) \ (↑(T ∩ F : Finset α) : Set α) = ↑(T \ F : Finset α) := by
    ext x
    simp only [Finset.mem_coe,Finset.mem_inter,Finset.mem_sdiff,Set.mem_diff]
    tauto
  have hb : (↑(T ∩ F : Finset α) : Set α) ⊆ T := Finset.coe_subset.mpr Finset.inter_subset_left
  rw [outside_difference μ T.finite_toSet.countable (T ∩ F).finite_toSet.countable,
    ha,Set.diff_eq_empty.mpr hb,measureReal_empty,sub_zero]

theorem margin_iff_agreement (F : Finset α) (hL : 1 ≤ L) :
    ChainOptima.Margin F L μ ↔
      ∀ (T U : Finset α), LinearSet T → LinearSet U →
        (∀ x ∈ F, (x ∈ T ↔ x ∈ U)) →
        (L-1) * (μ.real (U : Set α)ᶜ - chainDistance μ) ≤
          L * (μ.real (T : Set α)ᶜ - chainDistance μ) := by
  constructor
  · intro h T U ht _ he
    have hs : (↑(T ∩ F : Finset α) : Set α) ⊆ U := by
      intro x hx
      obtain ⟨hx',hx''⟩ := Finset.mem_inter.mp hx
      exact (he x hx'').mp hx'
    have hm := measureReal_mono (μ := μ) (Set.compl_subset_compl.mpr hs)
    rw [truncate_cost] at hm
    linarith only [h T ht,mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hL)]
  intro h T ht
  have hu : LinearSet (T ∩ F) := fun _ _ hx hy =>
    ht (Finset.mem_inter.mp hx).1 (Finset.mem_inter.mp hy).1
  have hh := h T (T ∩ F) ht hu (fun x hx => by simp [hx])
  rw [truncate_cost] at hh
  linarith only [hh]

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (C : Family E α) {g : ι → E →ₗ[ℝ] ℝ}

theorem model_margin (hk : Submodule.span ℝ C.cone = ⊤) (hd : DominationFor C.cone ι)
    (hg : C.formula g) (hL : 1 ≤ L) :
    ∃ F : Finset α, ∀ p ∈ C.cone, ChainOptima.Margin F L (C.law p) := by
  obtain ⟨F,hF⟩ := finite_agreement C hk hd hg L
  refine ⟨F,?_⟩
  intro p hp
  apply (margin_iff_agreement _ F hL).mpr
  intro T U ht hu he
  have hh := hF T U ht hu he p hp
  rwa [C.cost_eq hp,C.cost_eq hp] at hh

theorem domination_margin (hk : Submodule.span ℝ C.cone = ⊤) (hd : DominationFor C.cone ι)
    (hg : C.formula g) : C.uniformMargin := ⟨2,one_lt_two,model_margin C hk hd hg one_le_two⟩

end TangentChains
