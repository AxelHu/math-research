import ResonantClocks.ProductTestMinimum
import DiagonalDimension.Chain

/-! Quotient-label entropy is submodular at every finite level.
For the intersection we observe a pair of keys. For the sum we observe
a common function of the keys, so conditioning gives the inequality. -/
noncomputable section
namespace ResonantClocks.LabelTests
open PadicOverlap Filter Topology

variable {Y : Type*} [AddCommGroup Y] [Module ℝ Y]
    (H : Set (Y →ₗ[ℝ] Y))

open PadicOverlap.Law DiagonalDimension Module

theorem stable_inf {U V : Submodule ℝ Y} (hu : Stable H U) (hv : Stable H V) :
    Stable H (U ⊓ V) := fun T hT =>
  (Submodule.map_inf_le T).trans (inf_le_inf (hu T hT) (hv T hT))

theorem stable_sup {U V : Submodule ℝ Y} (hu : Stable H U) (hv : Stable H V) :
    Stable H (U ⊔ V) := by
  intro T hT
  rw [Submodule.map_sup]
  exact sup_le_sup (hu T hT) (hv T hT)

def submodular (f : Submodule ℝ Y → ℝ) : Prop :=
  ∀ U V, Stable H U → Stable H V → f (U ⊓ V) + f (U ⊔ V) ≤ f U + f V

theorem quotient_eq (U : Submodule ℝ Y) {X : Type*} (f g : X → Y) :
    U.mkQ ∘ f = U.mkQ ∘ g ↔ ∀ x, f x - g x ∈ U := by
  rw [funext_iff]
  apply forall_congr'
  intro x
  change U.mkQ (f x) = U.mkQ (g x) ↔ _
  rw [← LinearMap.sub_mem_ker_iff,U.ker_mkQ]

theorem entropy_submodular {W X : Type*} [Fintype W] (μ : Law W) (A : W → X → Y)
    (U V : Submodule ℝ Y) :
    let f (M : Submodule ℝ Y) := μ.H (fun w => M.mkQ ∘ A w)
    f (U ⊓ V) + f (U ⊔ V) ≤ f U + f V := by
  let key (M : Submodule ℝ Y) (w : W) := M.mkQ ∘ A w
  have hmono {B C : Submodule ℝ Y} (h : B ≤ C) (w v : W) (hw : key B w = key B v) :
      key C w = key C v := by
    exact (quotient_eq C _ _).mpr fun x => h ((quotient_eq B _ _).mp hw x)
  have hab : μ.H (finer (key U) (key V)) = μ.H (key (U ⊓ V)) := by
    apply μ.H_congr
    intro w v
    simp only [finer,Prod.mk.injEq,key,quotient_eq,Submodule.mem_inf,forall_and]
  have hsv : μ.H (finer (key (U ⊔ V)) (key V)) = μ.H (key V) := by
    apply μ.H_congr
    intro w v
    exact ⟨fun he => (Prod.mk.inj he).2,fun he => Prod.ext (hmono le_sup_right w v he) he⟩
  have hi := CE_coarse μ (key U) (key (U ⊔ V)) (key V) (hmono le_sup_left)
  rw [CE,CE,hab,hsv] at hi
  change μ.H (key (U ⊓ V)) + μ.H (key (U ⊔ V)) ≤ μ.H (key U) + μ.H (key V)
  linarith only [hi]

variable {J : Type*} [Fintype J] {W X : J → ℕ → Type*} [∀ j n, Fintype (W j n)]
    (A : ∀ j n, W j n → X j n → Y) (μ : ∀ j n, Law (W j n)) (time : J → ℕ → ℝ)

theorem price_submodular {h : Submodule ℝ Y → ℝ} (hl : HasPrices H A μ time h)
    (ht : ∀ᶠ n in atTop, ∀ j, 0 ≤ time j n) :
    submodular H h := by
  intro U V hu hv
  apply le_of_tendsto_of_tendsto
    ((hl _ (stable_inf H hu hv)).add (hl _ (stable_sup H hu hv)))
    ((hl U hu).add (hl V hv))
  filter_upwards [ht] with n hn
  unfold level
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  rw [← add_div,← add_div]
  exact div_le_div_of_nonneg_right (entropy_submodular (μ j n) (A j n) U V) (hn j)

end ResonantClocks.LabelTests
