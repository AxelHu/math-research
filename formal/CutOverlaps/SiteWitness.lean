import CutOverlaps.SiteWidth

/-! A purely deterministic input on pairs of spelling products.
The index may be different for different pairs. The witnessing
prefix is chosen from the same finite family at every length. -/

noncomputable section
open Set Filter MobiusOverlaps.Cuts
namespace CutOverlaps.Guarded
open Components Angles Phase TestGeometry Geometric Amplitude

variable {A 𝕜 : Type*} [RCLike 𝕜] [Nonempty A] {g : A → 𝕜 → 𝕜}
    {I J : Set 𝕜} {r : RegularSystem g I J} [CompactSpace I]
    {L n q m : ℕ} {C u : ℝ} {z : I}

def offset (g : A → 𝕜 → 𝕜) (n : ℕ) (x y : Path A) (H : Word A m) :=
  contrast g (block 0 n y) (block 0 n x) ∘ product g H

theorem offset_le (r : RegularSystem g I J) (n : ℕ) (x y : Path A)
    (H : Word A m) (z : I) :
    ‖offset g n x y H z‖ ≤ dist (multiply r.inner n y) (multiply r.inner n x) := by
  rw [offset,Function.comp_apply,product,eval_contrast r]
  exact Action.at_le _ _ _

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]

def Witness (r : RegularSystem g I J) (z : I) (L n : ℕ) (u C : ℝ)
    (H : Fin q → Word A m) : Prop :=
  ∀ x : Path A, ∀ y ∈ (suffix A u n).atPoint x,
    period ((L+1)*n) ≤ dist (multiply r.inner n y) (multiply r.inner n x) →
    ∃ i, dist (multiply r.inner n y) (multiply r.inner n x) ≤
      C*‖offset g n x y (H i) z‖ ∧ Estimates I z (offset g n x y (H i)) C

def Witnesses (r : RegularSystem g I J) (z : I) : Prop :=
  ∀ L : ℕ, 0 < L → ∀ u : ℝ, 0 < u → u < 1 →
    ∃ (q m : ℕ) (H : Fin q → Word A m) (C : ℝ),
      1 ≤ C ∧ ∀ᶠ n : ℕ in atTop, Witness r z L n u C H

theorem Witness.mono {H : Fin q → Word A m} (w : Witness r z L n u C H)
    {B : ℝ} (high : C ≤ B) : Witness r z L n u B H := by
  intro x y same gap
  obtain ⟨i,low,good⟩ := w x y same gap
  exact ⟨i,low.trans (mul_le_mul_of_nonneg_right high (norm_nonneg _)),
    good.mono (Subset.refl _) high⟩

end CutOverlaps.Guarded
