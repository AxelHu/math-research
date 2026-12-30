module

public import FourAnalysis.Average

@[expose] public section

/-!
# Quadratic phases, inverse input and coordinate pairs

The quantitative inverse theorem enters as a predicate on the actual
group and a natural exponent. This module introduces no global axiom.
-/

namespace FourAnalysis

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

variable {X W : Type*} [AddCommGroup X] [AddCommGroup W]

/-- Genuine circle-valued phase polynomial on the displayed group. -/
def Quadratic (q : X → ℂ) : Prop :=
  (∀ z, ‖q z‖ = 1) ∧ ∀ a b c z, diff c (diff b (diff a q)) z = 1

lemma Quadratic.bounded {q : X → ℂ} (hq : Quadratic q) : Bounded q :=
  fun z => (hq.1 z).le

lemma Quadratic.mul {q r : X → ℂ} (hq : Quadratic q) (hr : Quadratic r) :
    Quadratic (fun z => q z * r z) := by
  constructor
  · intro z
    rw [norm_mul, hq.1, hr.1, one_mul]
  · intro a b c z
    simp only [diff_mul, hq.2, hr.2, one_mul]

lemma Quadratic.comp {q : W → ℂ} (hq : Quadratic q) (p : X →+ W) :
    Quadratic (q ∘ p) := by
  refine ⟨fun z => hq.1 (p z), ?_⟩
  intro a b c z
  rw [diff_comp, diff_comp, diff_comp, Function.comp_apply, hq.2]

lemma diff_conj (a : X) (f : X → ℂ) :
    diff a (fun x => conj (f x)) = fun x => conj (diff a f x) := by
  funext x
  simp [diff]

lemma Quadratic.conj {q : X → ℂ} (hq : Quadratic q) :
    Quadratic (fun x => conj (q x)) := by
  constructor
  · intro z
    rw [Complex.norm_conj, hq.1]
  · intro a b c z
    simp only [diff_conj, hq.2, map_one]

/-- Two readouts jointly give coordinates on the input group. -/
def Coordinates (A B : X →+ W) : Prop := Function.Bijective (A.prod B)

namespace Coordinates

variable {A B : X →+ W}

lemma symm (h : Coordinates A B) : Coordinates B A :=
  (Equiv.prodComm W W).bijective.comp h

def pair (h : Coordinates A B) : X ≃+ W × W := AddEquiv.ofBijective (A.prod B) h

lemma coords (h : Coordinates A B) (x : X) : h.pair x = (A x, B x) := rfl

lemma fst (h : Coordinates A B) (a b : W) : A (h.pair.symm (a, b)) = a :=
  congrArg Prod.fst (h.pair.apply_symm_apply (a, b))

lemma snd (h : Coordinates A B) (a b : W) : B (h.pair.symm (a, b)) = b :=
  congrArg Prod.snd (h.pair.apply_symm_apply (a, b))

/-- The translation which changes the first coordinate by a prescribed
amount while preserving the second. -/
def lift (h : Coordinates A B) : W →+ X :=
  h.pair.symm.toAddMonoidHom.comp (AddMonoidHom.inl W W)

lemma first_lift (h : Coordinates A B) (a : W) : A (h.lift a) = a := h.fst a 0

lemma second_lift (h : Coordinates A B) (a : W) : B (h.lift a) = 0 := h.snd a 0

lemma expand [Fintype X] [Fintype W] (h : Coordinates A B) (g : X → ℂ) :
    (𝔼 x, g x) = 𝔼 a, 𝔼 b, g (h.pair.symm (a, b)) := by
  calc
    _ = 𝔼 t, g (h.pair.symm t) :=
      (Fintype.expect_equiv h.pair.symm.toEquiv _ _ (fun _ => rfl)).symm
    _ = _ := mean_prod _

lemma uniform [Fintype X] [Fintype W] (h : Coordinates A B) (g : W → ℂ) :
    (𝔼 x, g (A x)) = 𝔼 a, g a := by
  rw [h.expand]
  simp_rw [h.fst, Fintype.expect_const]

end Coordinates

variable [Fintype W]

/-- The eighth power of the uniformity norm, without fractional powers. -/
def U3Power (f : W → ℂ) : ℝ :=
  (𝔼 a, 𝔼 b, 𝔼 c, 𝔼 z, diff c (diff b (diff a f)) z).re

/-- Quantitative inverse theorem on this group, including the endpoint.
The accompanying paper proves the input for groups of bounded exponent. -/
def Inverse (W : Type*) [AddCommGroup W] [Fintype W] (C : ℕ) : Prop :=
  ∀ f : W → ℂ, Bounded f → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 → δ ^ 8 ≤ U3Power f →
    ∃ q : W → ℂ, Quadratic q ∧ δ ^ C ≤ ‖𝔼 z, f z * conj (q z)‖

end
end FourAnalysis
