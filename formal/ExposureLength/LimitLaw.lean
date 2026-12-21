import ExposureLength.LimitCount

/-! Simultaneous deletion for a finite family of at least two
limiting positive minorants. The same original sublist preserves
every contact, the complete zero set and all the ratio witnesses. -/

noncomputable section
namespace TangentChains.LimitRank

open Reduction Deletion Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {R : E → ℝ} {g h f : E →ₗ[ℝ] ℝ}
    {D : Submodule ℝ (E →ₗ[ℝ] ℝ)} {x : E}

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
    {F : ι → E →ₗ[ℝ] ℝ} {G : κ → E →ₗ[ℝ] ℝ} {s : Finset ι}

def familyCost (K : Set E) (R : E → ℝ) (m n : ℕ) :=
  ∀ {σ : Type*} [Fintype σ] (L : σ → E →ₗ[ℝ] ℝ), represents K R L →
    n ≤ m * (finrank ℝ E - finrank ℝ (Submodule.span ℝ (zeros K R)) - 2)
      + 1 + Fintype.card σ

variable [FiniteDimensional ℝ E]

theorem simultaneous_delete (hk : ConeHyp K) (hm : MaximumOn K F R)
    (ha : ∀ j, Support K R (G j)) (hn : 2 ≤ Fintype.card κ) :
    ∃ (s : Finset ι) (V : E → ℝ), Exact K F R s V ∧
      familyCost K R (Fintype.card κ) s.card ∧ ¬Stable K V ∧
      ∀ j, Support K V (G j) ∧ (∀ x ∈ K, G j x = R x → V x = R x) := by
  obtain ⟨j⟩ : Nonempty κ := Fintype.card_pos_iff.mp (by omega)
  have hr := (ha j).nonnegative
  have hf := (ha j).unstable
  obtain ⟨s,a⟩ := choose_all hk hm ha
  obtain ⟨t,ht,hsub,hact,hcov,hc⟩ := a.complete hk hm hr hf hn
  obtain ⟨b,_,he,hb⟩ := select_cuts hk hm hr
  obtain ⟨V,hV⟩ := join hm ht hact hcov he
  have hle (i) (x) (hx : x ∈ K) : G i x ≤ V x :=
    a.dominates i _ hx _ fun k hk' =>
      (hV.maximum _ hx).1 ⟨k,Finset.mem_union_left _ (hsub hk')⟩
  have hv (i) := (ha i).transfer hV (hle i)
  refine ⟨t ∪ b,V,hV,?_,(hv j).unstable,fun i => ⟨hv i,fun _ hx => hV.contact (hle i) hx⟩⟩
  intro σ _ L hL
  exact (Finset.card_union_le t b).trans (Nat.add_le_add hc (hb L hL))

theorem simultaneous_original (hk : ConeHyp K) (hm : MaximumOn K F R)
    (ha : ∀ j, ∃ w ∈ stdSimplex ℝ ι, average F w = G j)
    (hg : ∀ j, G j ∈ DualFace K R) (hl : ∀ j, ContactLimit K R (G j))
    (hn : 2 ≤ Fintype.card κ) :
    ∃ (s : Finset ι) (V : E → ℝ), Exact K F R s V ∧
      familyCost K R (Fintype.card κ) s.card ∧ ¬Stable K V ∧
      ∀ j, Support K V (G j) ∧ (∀ x ∈ K, G j x = R x → V x = R x) := by
  refine simultaneous_delete hk hm (fun j => ⟨hg j,?_,hl j⟩) hn
  obtain ⟨w,hw,he⟩ := ha j
  rw [← he]
  exact fun _ hx => average_le hw hm hx

end TangentChains.LimitRank
