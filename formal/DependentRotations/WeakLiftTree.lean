import DependentRotations.WeakLiftSelect

/-!
# Following the last ancestor on a finite mesh
-/

noncomputable section
namespace DependentRotations.Mixing.Two
open Single

variable {I K : Type*} [PartialOrder I] [OrderBot I] [Group K]
  {H : Subgroup K} {d : K → K → ℝ} {a b : H} {s C η : ℝ} {x : I → H} {τ : I → ℝ}

/-- A rooted tree, possibly with infinitely many vertices and dense branches.
The height function bounds the length of the target path on each branch. -/
structure SmallTree (d : K → K → ℝ) (s C η : ℝ) (x : I → H) (τ : I → ℝ) : Prop where
  branch : ∀ i j k : I, i ≤ k → j ≤ k → i ≤ j ∨ j ≤ i
  start : x ⊥ = 1
  zero : τ ⊥ = 0
  nonneg : ∀ i, 0 ≤ τ i
  radius : ∀ i, τ i ≤ η * s
  budget : ∀ i, (C / s) * τ i ≤ η
  control : ∀ i j, i ≤ j → d (x i).val (x j).val ≤ τ j - τ i

structure MeshFit (d : K → K → ℝ) (a b : H) (s C : ℝ) (x : I → H) (τ : I → ℝ)
    (F : I → H × H) (S : Finset I) : Prop where
  root : F ⊥ = 1
  image : ∀ i ∈ S, imagePair a b (F i) = x i
  step : ∀ i ∈ S, ∀ j ∈ S, i ≤ j → freeDist d (F j) (F i) ≤ (C / s) * (τ j - τ i)

theorem append_lift (hd : BracketDistance d) (hC : 0 ≤ C / s) (ho : LiftsAt d a b s C η)
    (hx : SmallTree d s C η x τ) {S : Finset I} {F : I → H × H}
    (hF : MeshFit d a b s C x τ F S) (hbot : ⊥ ∈ S)
    {t r : I} (hr : r ∈ S) (hrt : r ≤ t) (hlast : ∀ i ∈ S, i ≤ t → i ≤ r) :
    ∃ q : H × H, imagePair a b q = x t ∧
      ∀ i ∈ S, i ≤ t → freeDist d q (F i) ≤ (C / s) * (τ t - τ i) := by
  have hsize := hF.step ⊥ hbot r hr bot_le
  rw [hF.root, hx.zero, sub_zero] at hsize
  have hmove : d (imagePair a b (F r)).val (x t).val ≤ τ t - τ r := by
    rw [hF.image r hr]
    exact hx.control r t hrt
  have hsmall := hmove.trans ((sub_le_self _ (hx.nonneg r)).trans (hx.radius t))
  obtain ⟨q, hq, he⟩ := ho (F r) (x t) (hsize.trans (hx.budget r)) hsmall
  refine ⟨q, hq, ?_⟩
  intro i hi hit
  apply (free_triangle hd q (F r) (F i)).trans
  apply (add_le_add (he.trans (mul_le_mul_of_nonneg_left hmove hC))
    (hF.step i hi r hr (hlast i hi hit))).trans
  exact le_of_eq (by ring)

end DependentRotations.Mixing.Two
