import ExposureLength.TangentDual

/-! A current face contains the marked line and a direction seen
by the chosen gauge. A nontrivial radial intersection forces at
least one term to remain in every positive cover. -/

noncomputable section
namespace TangentChains.Length

open Reduction
open scoped Classical

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K G : Set E} {p x : E} {h g : E →ₗ[ℝ] ℝ} {F : ι → E →ₗ[ℝ] ℝ}

structure Stage (K : Set E) (p x : E) (h : E →ₗ[ℝ] ℝ) (G : Set E) : Prop where
  region : Region G
  closed : IsClosed G
  sub : G ⊆ tangent K p
  line : p ∈ axis G
  point : x ∈ G
  positive : 0 < h x
  nonneg : h ∈ DualPos (tangent K p)
  detects : ∀ y ∈ tangent K p, h y = 0 ↔ y ∈ axis (tangent K p)

theorem Stage.outside (a : Stage K p x h G) : ¬G ⊆ axis (tangent K p) :=
  fun hn => a.positive.ne' (zero_axis a.nonneg (hn a.point))

theorem Stage.vanish (a : Stage K p x h G) : h p = 0 :=
  zero_axis a.nonneg ⟨a.sub a.line.1,a.sub a.line.2⟩

theorem Stage.next [FiniteDimensional ℝ E] (a : Stage K p x h G)
    (hg : g ∈ DualPos G) (he : g x = 0) : Stage K p x h (cut G g) :=
  ⟨cut_region a.region g,cut_closed a.closed g,fun _ hy => a.sub hy.1,
    cut_axis hg a.line,⟨a.point,he⟩,a.positive,a.nonneg,a.detects⟩

theorem Stage.positive_point [FiniteDimensional ℝ E] (a : Stage K p x h G)
    (hd : G ⊆ closure (radial K p ∩ G)) :
    ∃ k ∈ K ∩ G, 0 < h k := by
  by_contra! hn
  have hv : -h ∈ DualPos (K ∩ G) := fun k hk => neg_nonneg.mpr (hn k hk)
  have he : (-h) p = 0 := neg_eq_zero.mpr a.vanish
  have hu := nonneg_of_dense a.region a.line hd hv he _ a.point
  exact a.positive.not_ge (neg_nonneg.mp hu)

theorem Stage.afford [Fintype ι] (a : Stage K p x h G)
    (hy : PositiveCover (K ∩ G) F h) : extra K p G ≤ Fintype.card ι := by
  unfold extra
  split
  · exact Nat.zero_le _
  rename_i hn
  obtain ⟨y,hy',ho⟩ := Set.not_subset.mp hn
  have hp : 0 < h y := lt_of_le_of_ne (a.nonneg _ (a.sub hy'.2))
    (fun he => ho ((a.detects _ (a.sub hy'.2)).mp he.symm))
  obtain ⟨k,hk,t,rfl⟩ := radial_restrict a.region a.line hy'
  rw [map_add,map_smul,a.vanish,smul_zero,add_zero] at hp
  obtain ⟨i,_⟩ := hy _ hk hp
  exact Fintype.card_pos_iff.mpr ⟨i⟩

end TangentChains.Length
