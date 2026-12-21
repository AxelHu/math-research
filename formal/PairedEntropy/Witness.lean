import PairedEntropy.Trees

/-! Positive joint angular mass and heavy original ratios equal the two existential alphabets. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

namespace PairedEntropy


variable {Ω I K : Type*} [Fintype Ω] [Fintype K] (μ : Law Ω)

theorem selected_iff (f : Ω → I) (g : Ω → K) (good : Ω → Prop)
    {x : Ω} (hx : 0 < μ.w x) (a : K) :
    a ∈ selected μ f g good x ↔
      0 < (μ.fibre f (f x)).mass (fun y => g y = a ∧ good y) := by
  constructor
  · intro ha
    obtain ⟨y,⟨he,hg,hy⟩,h₁⟩ := mem_reached.mp ha
    have hp : 0 < (μ.fibre f (f x)).w y := by
      rw [μ.fibre_eq f hx he]
      exact div_pos hy (μ.massAt_pos _ hx)
    exact Law.mass_of_mem _ _ hp ⟨h₁,hg⟩
  · intro ha
    obtain ⟨y,⟨h₁,hg⟩,hp⟩ := Law.positive_atom _ _ ha
    obtain ⟨he,hy⟩ := μ.in_fibre f hx hp
    exact mem_reached.mpr ⟨y,⟨he,hg,hy⟩,h₁⟩

theorem heavy_iff (f : ℕ → Ω → K) {J : ℕ} (hn : Nested f J)
    {p : ℝ} (hp : 0 < p) {i : ℕ} (hi : i < J) {x : Ω} (hx : 0 < μ.w x) (a : K) :
    a ∈ selected μ (f i) (f (i+1)) (fun y => ¬light μ f p i y) x ↔
      p ≤ (μ.fibre (f i) (f i x)).mass (fun y => f (i+1) y = a) := by
  have hm {y} (he : f i y = f i x) (ha : f (i+1) y = a) :
      (μ.fibre (f i) (f i x)).mass (fun y => f (i+1) y = a) =
        μ.massAt (f (i+1)) y / μ.massAt (f i) y := by
    rw [← ha,← show μ.massAt (f i) x = μ.massAt (f i) y by rw [Law.massAt,Law.massAt,he]]
    exact μ.fibre_child (hn _ _ (Nat.le_succ i) hi) hx he
  constructor
  · intro ha
    obtain ⟨y,⟨he,hw,hy⟩,ha⟩ := mem_reached.mp ha
    rw [hm he ha]
    exact le_of_not_gt fun hh => hw ((light_ratio μ f hy).mpr hh)
  · intro ha
    obtain ⟨y,he,hq⟩ := Law.positive_atom _ _ (hp.trans_le ha)
    obtain ⟨hc,hy⟩ := μ.in_fibre _ hx hq
    rw [hm hc he] at ha
    exact mem_reached.mpr ⟨y,⟨hc,fun h => ha.not_gt ((light_ratio μ f hy).mp h),hy⟩,he⟩

end PairedEntropy
