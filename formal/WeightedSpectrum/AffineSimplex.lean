import WeightedSpectrum.AffineStrong

/-! Zero coordinates may be retained in the finite simplex or removed
from its positive support. All three functionals agree literally. -/

noncomputable section
namespace WeightedSpectrum.Affine
open Finset
open scoped Classical

theorem extend_functionals {A B : Finset Label} {u v : Label → ℝ}
    (hab : A ⊆ B) (he : ∀ g ∈ A, u g = v g) (hz : ∀ g ∈ B, g ∉ A → v g = 0)
    (p : Label → ℝ) :
    shannon A u = shannon B v ∧ duration A u = duration B v ∧
      divergence A u p = divergence B v p := by
  unfold shannon duration divergence
  have hs (f : Label → ℝ → ℝ) :
      ∑ g ∈ A, u g * f g (u g) = ∑ g ∈ B, v g * f g (v g) := by
    refine sum_subset_zero_on_sdiff hab (fun g hg => ?_) (fun g hg => ?_)
    · obtain ⟨hg',hnot⟩ := mem_sdiff.mp hg
      rw [hz g hg' hnot, zero_mul]
    · rw [he g hg]
  exact ⟨congrArg Neg.neg (hs fun _ x => Real.log x), hs fun g _ => -Real.log g.1,
    hs fun g x => Real.log x - Real.log (p g)⟩

theorem extend_score {A B : Finset Label} {u v : Label → ℝ}
    (hab : A ⊆ B) (he : ∀ g ∈ A, u g = v g) (hz : ∀ g ∈ B, g ∉ A → v g = 0)
    (p : Label → ℝ) : score A u p = score B v p := by
  obtain ⟨hh,ht,hk⟩ := extend_functionals hab he hz p
  rw [score, score, hh, ht, hk]

namespace System
variable (S : System)

/-- Coordinates outside the finite product set are bounded dummy
coordinates. They do not enter the sum or any of the objectives. -/
def simplex (n : ℕ) : Set (Label → ℝ) :=
  Set.Icc (fun _ => 0) (fun _ => 1) ∩ {u | ∑ g ∈ S.products n, u g = 1}

theorem simplex_compact (n : ℕ) : IsCompact (S.simplex n) := by
  refine isCompact_Icc.inter_right (isClosed_eq ?_ continuous_const)
  exact continuous_finset_sum _ fun g _ => continuous_apply g

variable {S} {T : Finset Label} {ν : Label → ℝ} {n : ℕ}

theorem Law.zero_extension (h : S.Law n T ν) (p : Label → ℝ) :
    ∃ u ∈ S.simplex n, score T ν p = score (S.products n) u p := by
  let u := fun g => if g ∈ T then ν g else 0
  have he : ∀ g ∈ T, ν g = u g := fun _ hg => (if_pos hg).symm
  have hz : ∀ g ∈ S.products n, g ∉ T → u g = 0 := fun _ _ hg => if_neg hg
  refine ⟨u, ⟨⟨?_, ?_⟩, ?_⟩, extend_score h.supported he hz p⟩
  · intro g
    by_cases hg : g ∈ T
    · exact (h.positive g hg).le.trans_eq (he g hg)
    · exact le_of_eq (if_neg hg).symm
  · intro g
    by_cases hg : g ∈ T
    · exact (he g hg).ge.trans ((single_le_sum (f := ν)
        (fun j hj => (h.positive j hj).le) hg).trans_eq h.total)
    · exact (show u g = 0 from if_neg hg).le.trans zero_le_one
  · show ∑ g ∈ S.products n, u g = 1
    rw [← sum_subset h.supported hz]
    exact (sum_congr rfl fun g hg => (he g hg).symm).trans h.total

theorem simplex_positive_support (h : ν ∈ S.simplex n) :
    ∃ T, S.Law n T ν ∧ ∀ g ∈ S.products n, g ∉ T → ν g = 0 := by
  let T := (S.products n).filter (fun g => 0 < ν g)
  have hz : ∀ g ∈ S.products n, g ∉ T → ν g = 0 := by
    intro g hg hnot
    exact le_antisymm (le_of_not_gt fun hp => hnot (mem_filter.mpr ⟨hg,hp⟩)) (h.1.1 g)
  have hs : T ⊆ S.products n := filter_subset _ _
  exact ⟨T, ⟨hs, fun _ hg => (mem_filter.mp hg).2, (sum_subset hs hz).trans h.2⟩, hz⟩

theorem simplex_duration_pos (hn : 0 < n) (h : ν ∈ S.simplex n) :
    0 < duration (S.products n) ν := by
  obtain ⟨T, hl, hz⟩ := simplex_positive_support h
  have ht := (extend_functionals hl.supported (fun _ _ => rfl) hz ν).2.1
  exact (hl.duration_pos hn).trans_eq ht

theorem simplex_values (α : ℝ) (n : ℕ) :
    S.values α n = (fun u => score (S.products n) u (S.reference α n)) '' S.simplex n := by
  ext x
  constructor
  · rintro ⟨T,ν,h,rfl⟩
    obtain ⟨u, hu, he⟩ := h.zero_extension (S.reference α n)
    exact ⟨u, hu, he.symm⟩
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨T,hl,hz⟩ := simplex_positive_support hu
    exact ⟨_, _, hl, (extend_score hl.supported (fun _ _ => rfl) hz _).symm⟩

end System
end WeightedSpectrum.Affine
