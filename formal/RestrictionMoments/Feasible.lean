import RestrictionMoments.Translated

/-!
# Affine constraints with several old bins at the same slope
-/

namespace RestrictionMoments

noncomputable section
open Finset Module
open scoped Classical RealInnerProductSpace

variable {J E : Type*} [Fintype J]

variable {A B : Finset ℝ} {x : E → Space J} {a w : E → ℝ}
    {s : Finset (J → B)} {U : Submodule ℝ (Space J)}

def Feasible (s : Finset (J → B)) (U : Submodule ℝ (Space J)) :=
  ∀ u ∈ s, ∀ v ∈ s, sample u - sample v ∈ Uᗮ

def slice (x : E → Space J) (a : E → ℝ) (s : Finset (J → B)) (c e : E) :=
  s.filter fun u => shifted x a (sample u) e = shifted x a (sample u) c

theorem Feasible.refine_slice (hs : Feasible s U) (x : E → Space J) (a : E → ℝ) (c e : E) :
    Feasible (slice x a s c e) (extend U (x e - x c)) := by
  intro u hu v hv
  obtain ⟨hu, hu'⟩ := mem_filter.mp hu
  obtain ⟨hv, hv'⟩ := mem_filter.mp hv
  rw [extend_mem_iff, inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [shifted, index] at hu' hv'
  exact ⟨hs u hu v hv, by linarith⟩

theorem Feasible.equal_intercept (hs : Feasible s U) {c e f : E}
    (he : (slice x a s c e).Nonempty) (hf : (slice x a s c f).Nonempty)
    (hU : x e - x c ∈ U) (hx : x e = x f) : a e = a f := by
  obtain ⟨u, hu⟩ := he
  obtain ⟨v, hv⟩ := hf
  obtain ⟨hu, hu'⟩ := mem_filter.mp hu
  obtain ⟨hv, hv'⟩ := mem_filter.mp hv
  have hz := (Submodule.mem_orthogonal U _).mp (hs u hu v hv) _ hU
  simp only [shifted, index, ← hx] at hu' hv'
  rw [inner_sub_left, inner_sub_right, inner_sub_right] at hz
  linarith

variable [Fintype E]

def active (x : E → Space J) (a : E → ℝ) (s : Finset (J → B))
    (U : Submodule ℝ (Space J)) (c : E) :=
  univ.filter fun i => x i - x c ∈ U ∧ (slice x a s c i).Nonempty

theorem Feasible.card (hs : Feasible s U) (hA : 0 < A.card)
    (hi : ∀ i j, x i = x j → a i = a j → i = j)
    (ha : ∀ e j, x e j ∈ A) (c : E) :
    (active x a s U c).card ≤ A.card ^ finrank ℝ U := by
  let F := active x a s U c
  let y : ↥F → Space J := fun i => x i
  have hy : Function.Injective y := by
    intro i j hij
    have h₁ := (mem_filter.mp i.property).2
    have h₂ := (mem_filter.mp j.property).2
    exact Subtype.ext (hi _ _ hij (hs.equal_intercept h₁.2 h₂.2 h₁.1 hij))
  have hdiff : ∀ i ∈ (univ : Finset ↥F), ∀ j ∈ (univ : Finset ↥F), y i - y j ∈ U := by
    intro i _ j _
    have h₁ := (mem_filter.mp i.property).2.1
    have h₂ := (mem_filter.mp j.property).2.1
    simpa only [sub_sub_sub_cancel_right] using U.sub_mem h₁ h₂
  have h := grid_card y hy univ A hA (fun i _ => ha i) U hdiff
  simpa only [card_univ, Fintype.card_coe] using h

theorem mass_slice (s : Finset (J → B)) (x : E → Space J) (a w : E → ℝ)
    (c : E) (g : (J → B) → ℝ) :
    (∑ u ∈ s, mass (shifted x a (sample u)) w (shifted x a (sample u) c) * g u) =
      ∑ e, w e * ∑ u ∈ slice x a s c e, g u := by
  simp only [mass, sum_mul, mul_sum, slice, sum_filter, ite_mul, mul_ite, zero_mul, mul_zero]
  exact sum_comm

end
end RestrictionMoments
