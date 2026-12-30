module

public import FourAnalysis.Integration
public import FourAnalysis.Parseval
public import FourAnalysis.Correction

@[expose] public section

/-!
# Reducing the commuting layer to ordinary correlations

The small correction e controls the remaining modulation by two
labels, e(t) and the restriction of the frequency to its target.
Thus one fixed second function suffices on a dense subfamily.
-/

namespace FourAnalysis.Inversion

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

open scoped Classical

variable {X : Type*} [AddCommGroup X] [Fintype X]
  {H : AddSubgroup (Space X)} {C : AddSubgroup X}
  {e : X →+ C} {p : X →+ (base H).range} {q : X → ℂ}

def label (H : AddSubgroup (Space X)) (e : X →+ C) (r : centre H) :
    C × AddChar C ℂ :=
  (e (base H r), (fibre H r).compAddMonoidHom C.subtype)

def residual (p : X →+ (base H).range) (e : X →+ C)
    (l : C × AddChar C ℂ) (x : X) : ℂ :=
  l.2 (e x) * sectionChar H (p x) l.1.val

lemma residual_unit (p : X →+ (base H).range) (e : X →+ C)
    (l : C × AddChar C ℂ) (x : X) : ‖residual p e l x‖ = 1 := by
  simp only [residual, norm_mul, AddChar.norm_apply, one_mul]

lemma factor_char (hp : ∀ x, (p x).val + (e x).val = x) (r : centre H) (x : X) :
    fibre H r x =
      sectionChar H (p x) (p (base H r)).val * residual p e (label H e r) x := by
  change fibre H r x = sectionChar H (p x) (p (base H r)).val *
    (fibre H r (e x).val * sectionChar H (p x) (e (base H r)).val)
  rw [mul_comm (fibre H r _), ← mul_assoc, ← AddChar.map_add_eq_mul, hp, section_swap,
    ← AddChar.map_add_eq_mul, hp]

def corrected (q g : X → ℂ) (p : X →+ (base H).range) (e : X →+ C)
    (l : C × AddChar C ℂ) (x : X) : ℂ :=
  (g x * q x) * residual p e l x

lemma corrected_bounded (hq : Quadratic q) {g : X → ℂ} (hg : Bounded g)
    (p : X →+ (base H).range) (e : X →+ C) (l : C × AddChar C ℂ) :
    Bounded (corrected q g p e l) :=
  (hg.mul hq.bounded).mul (fun x => (residual_unit p e l x).le)

lemma to_correlation (hp : ∀ x, (p x).val + (e x).val = x)
    (hq : Quadratic q)
    (hd : ∀ x t, diff t q x = q t * conj (sectionChar H (p x) (p t).val))
    (f g : X → ℂ) (r : centre H) :
    ‖amp (inclusion H r) f g‖ =
      ‖corr (f*q) (corrected q g p e (label H e r)) (base H r)‖ := by
  have he : q (base H r) * amp (inclusion H r) f g =
      corr (f*q) (corrected q g p e (label H e r)) (base H r) := by
    unfold amp corr
    rw [mul_expect]
    refine expect_congr rfl (fun x _ => ?_)
    change q (base H r) * (f (x+base H r) * conj (fibre H r x) * conj (g x)) = _
    rw [factor_char hp, corrected, Pi.mul_apply, ← recover_diff hq.1 (base H r) x, hd]
    simp only [map_mul]
    let t := base H r
    let a := residual p e (label H e r) x
    let b := sectionChar H (p x) (p t).val
    calc
      _ = q t * (f (x+t) * (conj b * conj a) * conj (g x)) * (q x * conj (q x)) := by
        rw [unit_mul_conj (hq.1 x), mul_one]
      _ = _ := by
        unfold t a b
        ring
  rw [← he, norm_mul, hq.1, one_mul]

/-- Character of the extracted Fourier coefficient, including the twist. -/
lemma freq_twisted (f : X → ℂ) (hq : Quadratic q) (ξ : AddChar X ℂ) :
    ∃ u : X → ℂ, Quadratic u ∧ ‖freq (f*q) ξ‖ = ‖𝔼 x, f x * conj (u x)‖ := by
  refine ⟨fun x => conj (q x) * ξ x, hq.conj.mul (quadratic_char ξ), ?_⟩
  simp only [freq, Pi.mul_apply, map_mul, Complex.conj_conj, mul_assoc]

end
end FourAnalysis.Inversion
