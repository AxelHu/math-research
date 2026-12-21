import JointImages.Digits.Copies

/-!
# Finite amplification with a quantitative separation threshold

The selected table works simultaneously for all scalar forms, regardless
of their arities. Its alphabet and global normalization may depend on the
seed, but do not depend on which forms will be tested.
-/

open Finset
noncomputable section
namespace JointImages.Digits

def Separated (δ : ℝ) (A : Finset ℝ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ |x - y|

/-- The usable constant κ may be extremely small. It depends only on the
fixed finite seed and appears only in the threshold on the scale. -/
theorem amplify {P : Finset ℝ} (hP : 2 ≤ P.card) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ l : ℕ, ∀ δ : ℝ, 0 < δ →
    δ * ((l : ℝ) + 1) * (P.card : ℝ) ^ l ≤ κ →
    ∃ A : Finset ℝ, (∀ x ∈ A, x ∈ Set.Icc (0 : ℝ) 1) ∧ Separated δ A ∧
      P.card ^ l ≤ 2 * A.card ∧
      ∀ {I : Type*} [Fintype I] [DecidableEq I] (c : I → ℝ),
        (outputs c A).card ≤ (outputs c P).card ^ l := by
  obtain ⟨M, hM, hbound, g, hg, hgap⟩ := seed_bounds hP
  refine ⟨g / (8 * M), by positivity, ?_⟩
  intro l δ hδ hk
  let R := 2 * P.card ^ l
  let s := 2 * ((l : ℝ) + 1) * (R * M)
  have hP0 : 0 < P.card := by omega
  have hR : 0 < R := by unfold R; positivity
  have hs : 0 < s := by unfold s; positivity
  have hscale : 2 * ((l : ℝ) * (R * M)) ≤ s := by
    rw [← mul_assoc]
    unfold s
    gcongr
    linarith
  have hr : 2 * (δ * s) ≤ g := by
    have hv := (le_div_iff₀ (by positivity : 0 < 8 * M)).mp hk
    unfold s R
    push_cast
    linarith only [hv]
  have hW : Fintype.card (Word P l) = P.card ^ l := by simp [Word]
  have hW0 : 0 < Fintype.card (Word P l) := by rw [hW]; positivity
  letI : Nonempty (Sample l R) := ⟨fun _ => ⟨0, hR⟩⟩
  obtain ⟨u, T, hT, hgood⟩ :=
    retain_half hW0 (collisions (R := R) (δ * s)) (by
      intro x y
      rw [hW]
      exact collision_count hgap hr x y)
  have hsep (x : Word P l) (hx : x ∈ T) (y : Word P l) (hxy : x ≠ y) :
      δ ≤ |point s u x - point s u y| := by
    refine point_gap hs (le_of_not_gt ?_)
    exact fun h => hgood x hx y (mem_filter.mpr ⟨mem_univ _, hxy, h⟩)
  have hinj : Set.InjOn (point (P := P) s u) ↑T := by
    intro x hx y _ he
    by_contra hxy
    have hv := hsep x hx y hxy
    rw [he, sub_self, abs_zero] at hv
    exact hδ.not_ge hv
  refine ⟨T.image (point s u), ?_, ?_, ?_, fun {_I} _ _ c => outputs_copies c u s T⟩
  · intro z hz
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    exact point_mem hs hbound hscale u x
  · intro z hz w hw hzw
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hz
    obtain ⟨y, _, rfl⟩ := mem_image.mp hw
    exact hsep x hx y (fun he => hzw (congrArg _ he))
  · rw [card_image_of_injOn hinj, ← hW]
    exact hT

end JointImages.Digits
