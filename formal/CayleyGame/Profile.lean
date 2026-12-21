import CayleyGame.Kernels
import Mathlib.GroupTheory.GroupAction.Quotient

/-! # Orbit sums, their abelianization and one anchored average -/

noncomputable section

namespace CayleyGame

variable {I X Q G : Type*} [Group G] (D : Type*) [Group D] [MulAction D X]

/-- Row symmetries preserve equality of questions at each fixed player. -/
def Symmetries (L : I → X → Q) : Prop :=
  ∀ d : D, ∀ i x y, L i x = L i y → L i (d • x) = L i (d • y)

/-- A substitution respects each of the original questions. -/
def Compatible (L : I → X → Q) (K : I → Subgroup G) [∀ i, (K i).Normal] (φ : X → G) : Prop :=
  ∀ i x y, L i x = L i y → QuotientGroup.mk' (K i) (φ x) = QuotientGroup.mk' (K i) (φ y)

/-- Constancy on the orbit of x, modulo B. -/
def Stable (B : Subgroup G) [B.Normal] (φ : X → G) (x : X) : Prop :=
  ∀ u : D, QuotientGroup.mk' B (φ (u • x)) = QuotientGroup.mk' B (φ x)

variable [Fintype D]

/-- The trace counts each row with its stabilizer multiplicity. -/
def trace (g : X → G) (x : X) : Abelianization G :=
  ∏ u : D, Abelianization.of (g (u • x))

lemma trace_smul (g : X → G) (x : X) (v : D) :
    trace D g (v • x) = trace D g x := by
  exact Fintype.prod_equiv (Equiv.mulRight v) _ _ (fun u => by simp [mul_smul])

/-- The first application already produces a full orbit sum.
Every subsequent one contributes a factor of the group order. -/
def base (g : X → G) : ℕ → X → Abelianization G
  | 0, x => Abelianization.of (g x)
  | j + 1, x => (trace D g x) ^ (Fintype.card D ^ j)

lemma base_prod (g : X → G) (j : ℕ) (x : X) :
    ∏ u : D, base D g j (u • x) = base D g (j + 1) x := by
  cases j with
  | zero => simp [base, trace]
  | succ j =>
    simp only [base, trace_smul, Finset.prod_const, Finset.card_univ, ← pow_mul, pow_succ]

/-- The common offset disappears in every alternating word of even length. -/
def Profile (g : X → G) (j : ℕ) (φ : X → G) : Prop :=
  ∃ c : Abelianization G, ∀ x, Abelianization.of (φ x) = base D g j x * c

lemma profile_zero (g : X → G) : Profile D g 0 g :=
  ⟨1, fun _ => (mul_one _).symm⟩

/-- One anchor is used at every row. -/
def smooth (φ : X → G) (v x : X) : G :=
  (Finset.univ.toList.map (fun u : D => φ (u • x) * (φ v)⁻¹)).prod

lemma profile_smooth {g φ : X → G} {j : ℕ} (h : Profile D g j φ) (v : X) :
    Profile D g (j+1) (smooth D φ v) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c ^ Fintype.card D * ((Abelianization.of (φ v))⁻¹ ^ Fintype.card D), ?_⟩
  intro x
  unfold smooth
  rw [map_list_prod, List.map_map, Finset.prod_map_toList]
  simp only [Function.comp_apply, map_mul, map_inv, hc, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, base_prod, mul_assoc]

lemma compatible_smooth {L : I → X → Q} {K : I → Subgroup G} [∀ i, (K i).Normal]
    (hL : Symmetries D L) {φ : X → G} (h : Compatible L K φ) (v : X) :
    Compatible L K (smooth D φ v) := by
  intro i x y hxy
  unfold smooth
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
  congr 2
  funext a
  simp only [Function.comp_apply, map_mul, h i _ _ (hL a i x y hxy)]

lemma stable_smooth {B : Subgroup G} [B.Normal] {φ : X → G} {x : X}
    (h : Stable D B φ x) (v : X) : Stable D B (smooth D φ v) x := by
  intro u
  unfold smooth
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
  congr 2
  funext a
  simp only [Function.comp_apply, map_mul, ← mul_smul, h a, h (a * u)]

end CayleyGame
