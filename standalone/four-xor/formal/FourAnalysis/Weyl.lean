module

public import FourAnalysis.Polar
public import Mathlib.Analysis.Fourier.FiniteAbelian.Orthogonality

@[expose] public section

/-!
# Phase-space coefficients and a tensor identity

The tensor action uses a shift and its adjoint, rather than two copies
of the same shift. Its projective multiplier is the alternating
commutator, and averaging one variable will detect the radical.
-/

namespace FourAnalysis.Inversion

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

/-- Finite phase space, with the additive convention on the dual. -/
abbrev Space (X : Type*) [AddCommGroup X] := X × AddChar X ℂ

variable {X : Type*} [AddCommGroup X] [Fintype X]

def weyl (u : Space X) (f : X → ℂ) (x : X) : ℂ :=
  f (x + u.1) * conj (u.2 x)

def amp (u : Space X) (f g : X → ℂ) : ℂ :=
  𝔼 x, weyl u f x * conj (g x)

def skew (u v : Space X) : ℂ := u.2 v.1 * conj (v.2 u.1)

def tensor (u : Space X) (F : X × X → ℂ) (z : X × X) : ℂ :=
  F (z + (u.1, -u.1)) * (conj (u.2 z.1) * u.2 (z.2 - u.1))

lemma weyl_bounded (u : Space X) {f : X → ℂ} (hf : Bounded f) :
    Bounded (weyl u f) := by
  intro x
  simpa only [weyl, norm_mul, Complex.norm_conj, AddChar.norm_apply, mul_one] using hf (x + u.1)

lemma amp_le_one (u : Space X) {f g : X → ℂ} (hf : Bounded f) (hg : Bounded g) :
    ‖amp u f g‖ ≤ 1 := ((weyl_bounded u hf).mul hg.conj).mean

lemma gram_norm (u v : Space X) (f g : X → ℂ) :
    ‖amp u f (weyl v g)‖ = ‖amp (u-v) f g‖ := by
  have he : amp u f (weyl v g) = (u.2 v.1 * conj (v.2 v.1)) * amp (u-v) f g := by
    unfold amp
    rw [← mean_shift _ (-v.1), mul_expect]
    refine expect_congr rfl (fun x _ => ?_)
    simp only [weyl, Prod.fst_sub, Prod.snd_sub, AddChar.sub_apply, AddChar.map_neg_eq_conj,
      AddChar.map_add_eq_mul, map_mul, Complex.conj_conj, neg_add_cancel_right,
      show x + -v.1 + u.1 = x + (u.1 - v.1) by abel]
    ring
  rw [he, norm_mul, norm_mul, Complex.norm_conj, AddChar.norm_apply, AddChar.norm_apply,
    one_mul, one_mul]

lemma char_cancel (ξ : AddChar X ℂ) (x : X) : ξ x * conj (ξ x) = 1 :=
  unit_mul_conj (ξ.norm_apply x)

lemma tensor_bounded (u : Space X) {F : X × X → ℂ} (hF : Bounded F) :
    Bounded (tensor u F) := by
  intro z
  simp only [tensor, norm_mul, Complex.norm_conj, AddChar.norm_apply, mul_one]
  apply hF

lemma skew_norm (u v : Space X) : ‖skew u v‖ = 1 := by
  simp only [skew, norm_mul, Complex.norm_conj, AddChar.norm_apply, one_mul]

omit [Fintype X] in
lemma tensor_product (u v : Space X) (F : X × X → ℂ) (z : X × X) :
    tensor u (tensor v F) z = skew u v * tensor (u+v) F z := by
  have hz : z + (u.1, -u.1) + (v.1, -v.1) = z + (u.1 + v.1, -(u.1 + v.1)) := by
    ext <;> simp only [Prod.fst_add, Prod.snd_add] <;> abel
  have e : u.2 (z.2 - u.1) = u.2 (z.2 - (u.1 + v.1)) * u.2 v.1 := by
    rw [← AddChar.map_add_eq_mul, show z.2 - (u.1 + v.1) + v.1 = z.2 - u.1 by abel]
  simp only [tensor, skew, Prod.fst_add, Prod.snd_add, hz, AddChar.add_apply,
    e, show z.2 + -u.1 - v.1 = z.2 - (u.1 + v.1) by abel]
  rw [AddChar.map_add_eq_mul]
  simp only [map_mul]
  ring

lemma tensor_inner (u : Space X) (F J : X × X → ℂ) :
    (𝔼 z, tensor u F z * conj (tensor u J z)) = 𝔼 z, F z * conj (J z) := by
  rw [← mean_shift (fun z => F z * conj (J z)) (u.1, -u.1)]
  refine expect_congr rfl (fun z _ => ?_)
  let a := conj (u.2 z.1) * u.2 (z.2 - u.1)
  have ha : a * conj a = 1 := unit_mul_conj (by
    simp only [a, norm_mul, Complex.norm_conj, AddChar.norm_apply, one_mul])
  let z' := z + (u.1, -u.1)
  change (F z' * a) * conj (J z' * a) = _
  rw [map_mul, mul_mul_mul_comm, ha, mul_one]

lemma tensor_gram (u v : Space X) (F : X × X → ℂ) :
    (𝔼 z, tensor (u+v) F z * conj (tensor u F z)) =
      conj (skew u v) * 𝔼 z, tensor v F z * conj (F z) := by
  rw [← tensor_inner u (tensor v F) F, mul_expect]
  refine expect_congr rfl (fun z _ => ?_)
  rw [tensor_product, ← mul_assoc, ← mul_assoc, mul_comm (conj _),
    unit_mul_conj (skew_norm u v), one_mul]

def outer (f g : X → ℂ) (z : X × X) : ℂ := f z.1 * g z.2

omit [Fintype X] [AddCommGroup X] in
lemma outer_bounded {f g : X → ℂ} (hf : Bounded f) (hg : Bounded g) :
    Bounded (outer f g) := (hf.comp Prod.fst).mul (hg.comp Prod.snd)

lemma tensor_coeff (u : Space X) (f g : X → ℂ) :
    (𝔼 z, tensor u (outer f g) z * conj (outer g f z)) = (↑(‖amp u f g‖ ^ 2) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  unfold amp
  rw [mean_conj, Fintype.expect_mul_expect, mean_prod]
  refine expect_congr rfl (fun x _ => ?_)
  rw [← mean_shift (fun y => tensor u (outer f g) (x, y) * conj (outer g f (x, y))) u.1]
  refine expect_congr rfl (fun y _ => ?_)
  simp only [tensor, outer, weyl, Prod.fst_add, Prod.snd_add, add_sub_cancel_right,
    add_neg_cancel_right, map_mul, Complex.conj_conj]
  ring

end
end FourAnalysis.Inversion
