import RestrictionMoments.Grid

/-!
# Adding an equation to a grid of linear tests
-/

namespace RestrictionMoments

noncomputable section
open Finset Module
open scoped Classical RealInnerProductSpace

variable {J E : Type*} [Fintype J]

def extend (U : Submodule ℝ (Space J)) (x : Space J) :=
  U ⊔ Submodule.span ℝ {x}

theorem extend_mem_iff (U : Submodule ℝ (Space J)) (x z : Space J) :
    z ∈ (extend U x)ᗮ ↔ z ∈ Uᗮ ∧ ⟪x, z⟫ = 0 := by
  rw [Submodule.mem_orthogonal, Submodule.mem_orthogonal]
  constructor
  · intro h
    have hx : x ∈ Submodule.span ℝ ({x} : Set (Space J)) :=
      Submodule.subset_span (Set.mem_singleton _)
    exact ⟨fun u hu => h u ((show U ≤ extend U x from le_sup_left) hu), h x ((show Submodule.span ℝ {x} ≤ extend U x from le_sup_right) hx)⟩
  · rintro ⟨hU, hx⟩ v hv
    obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.mp hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy
    rw [inner_add_left, hU u hu, real_inner_smul_left, hx, mul_zero, add_zero]

theorem extend_eq {U : Submodule ℝ (Space J)} {x : Space J} (hx : x ∈ U) :
    extend U x = U :=
  sup_eq_left.mpr ((Submodule.span_singleton_le_iff_mem x U).mpr hx)

theorem extend_rank_le (U : Submodule ℝ (Space J)) (x : Space J) :
    finrank ℝ (extend U x) ≤ finrank ℝ U + 1 := by
  by_cases hx : x = 0
  · subst x
    rw [extend_eq (U.zero_mem)]
    exact Nat.le_succ _
  have he := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span ℝ {x})
  rw [finrank_span_singleton hx] at he
  exact (Nat.le_add_right _ _).trans he.le

theorem rank_complement {U : Submodule ℝ (Space J)} {x : Space J} (hx : x ∉ U) :
    finrank ℝ (extend U x)ᗮ + 1 = finrank ℝ Uᗮ := by
  have hlt : U < extend U x := by
    refine lt_of_le_not_ge le_sup_left fun h => hx ?_
    exact (Submodule.span_singleton_le_iff_mem x U).mp (le_trans le_sup_right h)
  have h₁ := Submodule.finrank_lt_finrank_of_lt hlt
  have h₂ := extend_rank_le U x
  have h₃ := (extend U x).finrank_add_finrank_orthogonal
  have h₄ := U.finrank_add_finrank_orthogonal
  omega

variable {B : Finset ℝ}

def sample (u : J → B) : Space J :=
  WithLp.toLp 2 (fun j => (u j).val)

omit [Fintype J] in
theorem sample_injective : Function.Injective (sample (J := J) (B := B)) := by
  intro u v h
  funext j
  exact Subtype.ext ((PiLp.ext_iff.mp h) j)

theorem sample_grid (hB : 0 < B.card) (s : Finset (J → B))
    (U : Submodule ℝ (Space J))
    (h : ∀ a ∈ s, ∀ b ∈ s, sample a - sample b ∈ U) :
    s.card ≤ B.card ^ finrank ℝ U :=
  grid_card sample sample_injective s B hB (fun a _ j => (a j).property) U h

theorem sample_annihilator (hB : 0 < B.card) (U : Submodule ℝ (Space J)) :
    ((univ : Finset (J → B)).filter fun u => sample u ∈ Uᗮ).card ≤
      B.card ^ finrank ℝ Uᗮ :=
  sample_grid hB _ Uᗮ (fun _ ha _ hb =>
    Uᗮ.sub_mem (mem_filter.mp ha).2 (mem_filter.mp hb).2)

variable {x : E → Space J} {A : Finset ℝ}

theorem flat_card [Fintype E] (hx : Function.Injective x) (hA : 0 < A.card)
    (ha : ∀ e j, x e j ∈ A)
    (U : Submodule ℝ (Space J)) (c : Space J) :
    (univ.filter fun e => x e - c ∈ U).card ≤ A.card ^ finrank ℝ U := by
  refine grid_card x hx _ A hA (fun a _ => ha a) U ?_
  intro a ha b hb
  simpa only [sub_sub_sub_cancel_right] using
    U.sub_mem (mem_filter.mp ha).2 (mem_filter.mp hb).2

end
end RestrictionMoments
