import ExposureLength.LimitSpace

/-! The codimension-three uniqueness conclusion holds for all
minorizing positive normals with limiting contacts. They need not
be convex combinations of the given rows. -/

noncomputable section
namespace TangentChains.LimitRank

open Reduction Deletion Module
open scoped Classical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : Set E} {R : E → ℝ} {g h f : E →ₗ[ℝ] ℝ}
    {D : Submodule ℝ (E →ₗ[ℝ] ℝ)} {x : E}

variable [FiniteDimensional ℝ E]

structure Support (K : Set E) (R : E → ℝ) (g : E →ₗ[ℝ] ℝ) : Prop where
  normal : g ∈ DualFace K R
  below : ∀ x ∈ K, g x ≤ R x
  contact : ContactLimit K R g

theorem Support.unstable (a : Support K R g) : ¬Stable K R :=
  a.contact.lower a.normal (fun _ hx => ⟨a.below _ hx,le_rfl⟩) (Set.Subset.refl _)

theorem Support.nonnegative (a : Support K R g) : ∀ x ∈ K, 0 ≤ R x :=
  fun _ hx => (a.normal _ hx).1.trans (a.below _ hx)

theorem Support.reaches (a : Support K R g) : ∃ x ∈ K, 0 < R x ∧ g x = R x := by
  obtain ⟨_,_,_,x,hx,hp,_,he⟩ := a.contact 1 one_pos
  exact ⟨x,hx,hp,he⟩

theorem Support.nonzero (a : Support K R g) : g ≠ 0 := by
  obtain ⟨x,_,hp⟩ := a.contact.positive
  intro he
  rw [he,LinearMap.zero_apply] at hp
  exact hp.false

theorem Support.mem (a : Support K R g) : g ∈ controlledNormals K R :=
  in_controlledNormals a.normal a.below

theorem Support.eq_of_span (a : Support K R g) (b : Support K R h)
    (he : h ∈ Submodule.span ℝ ({g} : Set (E →ₗ[ℝ] ℝ))) : h = g := by
  obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp he
  have he' (x : E) : h x = c * g x := by
    rw [← hc,LinearMap.smul_apply,smul_eq_mul]
  obtain ⟨x,hx,hp,hg⟩ := a.reaches
  have hle := b.below x hx
  rw [he',hg] at hle
  have h1 : c ≤ 1 := le_of_mul_le_mul_right (by rw [one_mul]; exact hle) hp
  obtain ⟨y,hy,hp',hh⟩ := b.reaches
  rw [he'] at hh
  have hy' : 0 < g y := (a.normal _ hy).1.lt_of_ne fun hz => hp'.ne
    (by rw [← hh,← hz,mul_zero])
  have h2 : 1 ≤ c := le_of_mul_le_mul_right (by rw [one_mul,hh]; exact a.below _ hy) hy'
  rw [le_antisymm h1 h2,one_smul] at hc
  exact hc.symm

theorem Support.first_step (a : Support K R g) :
    (⊥ : Submodule ℝ (E →ₗ[ℝ] ℝ)) < Submodule.span ℝ ({g} : Set (E →ₗ[ℝ] ℝ)) :=
  lt_of_le_not_ge bot_le fun h => a.nonzero
    (by simpa using h (Submodule.subset_span (Set.mem_singleton g)))

theorem Support.min_codimension (a : Support K R g) :
    finrank ℝ (flatSpace K R) + 3 ≤ finrank ℝ E := by
  have hp := Submodule.finrank_lt_finrank_of_lt (show
      (⊥ : Submodule ℝ (E →ₗ[ℝ] ℝ)) < controlledNormals K R from
    lt_of_le_not_ge bot_le fun h => a.nonzero (by simpa using h a.mem))
  rw [finrank_bot] at hp
  exact (Nat.add_le_add_left (Nat.add_le_add_right hp 2) _).trans
    (rank_cost a.nonnegative a.unstable)

theorem Support.distinct_cost (a : Support K R g) (b : Support K R h) (hne : h ≠ g) :
    finrank ℝ (flatSpace K R) + 4 ≤ finrank ℝ E := by
  have h1 := Submodule.finrank_lt_finrank_of_lt a.first_step
  rw [finrank_bot] at h1
  have h2 : Submodule.span ℝ ({g} : Set (E →ₗ[ℝ] ℝ)) < controlledNormals K R := by
    refine lt_of_le_not_ge (Submodule.span_le.mpr ?_) fun he =>
      hne (a.eq_of_span b (he b.mem))
    rintro _ rfl
    exact a.mem
  have h3 := Submodule.finrank_lt_finrank_of_lt h2
  have hp := lt_of_le_of_lt (Nat.succ_le_of_lt h1) h3
  exact (Nat.add_le_add_left (Nat.add_le_add_right hp 2) _).trans
    (rank_cost a.nonnegative a.unstable)

theorem unique_low_codimension (a : Support K R g) (b : Support K R h)
    (hd : finrank ℝ E ≤ finrank ℝ (flatSpace K R) + 3) : h = g := by
  by_contra hne
  have hcost := a.distinct_cost b hne
  omega

end TangentChains.LimitRank
