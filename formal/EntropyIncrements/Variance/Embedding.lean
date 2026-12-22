import EntropyIncrements.Variance.Common

/-!
# One additive model for every factor

The union of the label supports is countable. The real map only has
to be injective on the subgroup they span. Extending to the ambient
group lets us pull back arbitrary bounded tests by composition.
-/

noncomputable section
open Finset Filter Real
open scoped Topology

namespace EntropyIncrements.Gauss.Factors

universe u v
open Module Submodule

variable {G : Type v} [AddCommGroup G] {J : Type*} [Fintype J]
  {F : J → Factor.{u} G} {j₀ : J} {w : J → ℝ}

namespace Factor

def realMap (P : Factor.{u} G) (φ : G →ₗ[ℤ] ℝ) : Factor.{u} ℝ where
  Ω := P.Ω
  w := P.w
  X i x := φ (P.X i x)
  pos := P.pos
  total := P.total
  finite := P.finite

theorem image_Y (P : Factor.{u} G) (φ : G →ₗ[ℤ] ℝ) :
    (P.realMap φ).Y = φ ∘ P.Y := by
  funext a
  simp only [Y, Function.comp_apply,map_sum, realMap]

theorem model [IsAddTorsionFree G] (F : J → Factor.{u} G) :
    ∃ φ : G →ₗ[ℤ] ℝ, ∀ j, ∀ A : Finset Bool,
      subsetEntropy (F j).w (F j).X A =
      subsetEntropy ((F j).realMap φ).w ((F j).realMap φ).X A := by
  letI : ∀ j i, Countable ((F j).Ω i) :=
    fun j i => countable_labels ((F j).pos i) ((F j).total i)
  let values := fun a : Σ j, Σ i, (F j).Ω i => (F a.1).X a.2.1 a.2.2
  let N := span ℤ (Set.range values)
  obtain ⟨ψ,hψ⟩ := countable_real_embedding N
  obtain ⟨φ,hφ⟩ := (Baer.of_divisible ℝ).extension_property N.subtype N.subtype_injective ψ
  have inj (x y : G) (hx : x ∈ N) (hy : y ∈ N) : x = y ↔ φ x = φ y := by
    refine ⟨congrArg φ,fun he => ?_⟩
    have hh : ψ ⟨x,hx⟩ = ψ ⟨y,hy⟩ := by
      rw [← hφ]
      exact he
    exact congrArg Subtype.val (hψ hh)
  refine ⟨φ,fun j A => ?_⟩
  have mem (a : (F j).Label) : (∑ i ∈ A, (F j).X i (a i)) ∈ N := by
    exact N.sum_mem fun i _ => subset_span
      (show (F j).X i (a i) ∈ Set.range values from ⟨⟨j,i,a i⟩,rfl⟩)
  unfold subsetEntropy
  apply countable_fibres
  intro a b
  have hh := inj _ _ (mem a) (mem b)
  rw [map_sum,map_sum] at hh
  exact hh

end Factor

namespace Criterion

theorem image (h : Criterion F j₀ w) (φ : G →ₗ[ℤ] ℝ) :
    Criterion (fun j => (F j).realMap φ) j₀ w where
  weights := h.weights
  common j f hf := by
    simp only [Factor.image_Y]
    exact h.common j (f ∘ φ) (by obtain ⟨M,hM⟩ := hf; exact ⟨M,fun x => hM (φ x)⟩)
  bound f hf := by
    simp only [Factor.gain,Factor.spread,Factor.image_Y]
    exact h.bound (f ∘ φ) (by obtain ⟨M,hM⟩ := hf; exact ⟨M,fun x => hM (φ x)⟩)

end Criterion

end EntropyIncrements.Gauss.Factors
