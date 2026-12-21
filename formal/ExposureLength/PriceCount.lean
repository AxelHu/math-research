import ExposureLength.PriceUpdate

/-! The total number of essential inequalities is bounded by the
sum of two codimensions. Failure of domination saves one slot. -/

noncomputable section
namespace TangentChains.Deletion

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K C : Set E} {S T : Finset ι} {U D W : Submodule ℝ E}
    {F : ι → E →ₗ[ℝ] ℝ} {h : E →ₗ[ℝ] ℝ} {r : ℕ}
    {p i j : ι} {z : ι → E} {x : E}

open Module

variable [FiniteDimensional ℝ E]

theorem cut_dim {L : Submodule ℝ E} (hx : x ∈ L) (hp : 0 < h x) :
    finrank ℝ (L ⊓ h.ker : Submodule ℝ E) < finrank ℝ L := by
  apply Submodule.finrank_lt_finrank_of_lt
  exact lt_of_le_not_ge inf_le_left fun he =>
    hp.ne' (LinearMap.mem_ker.mp (he hx).2)

theorem Budget.count (b : Budget C S U D W F h r) :
    S.card + 2 * finrank ℝ U + r ≤ finrank ℝ D + finrank ℝ W := by
  induction S using Finset.strongInductionOn generalizing C D W with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with he|hs
    · have hw := Submodule.finrank_mono b.uw
      have hd := Submodule.finrank_mono b.ud
      rw [he,Finset.card_empty]
      have hr := b.slack
      by_cases h1 : r = 1
      · obtain ⟨x,hx,hp,_⟩ := b.reserve h1
        have hlt := Submodule.finrank_lt_finrank_of_lt
          (lt_of_le_not_ge b.ud fun he' => hp.ne' (b.zero _ (he' hx)))
        omega
      omega
    obtain ⟨p,hp⟩ := hs
    choose! z hz using b.points
    have hstep := b.update hp hz
    have hsub : remain S F p z ⊂ S :=
      ⟨fun _ h => (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2,
        fun h => (Finset.mem_erase.mp (Finset.mem_filter.mp (h hp)).1).1 rfl⟩
    have hbound := ih _ hsub hstep
    have hdim := cut_dim (b.inside _ (hz _ hp).1) (hz _ hp).2.1
    have hcard := Finset.card_erase_add_one hp
    rcases b.loss_bound hp hz with hl|⟨hl,hw⟩
    · have hdw := Submodule.finrank_mono
        (show W ⊓ (F p).ker ≤ W from inf_le_left)
      omega
    have hdw := cut_dim hw (hz _ hp).2.1
    omega

end TangentChains.Deletion
