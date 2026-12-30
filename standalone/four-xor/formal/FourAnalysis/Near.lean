module

public import FourAnalysis.Endpoint
public import FourAnalysis.Residual

@[expose] public section

/-!
# Exact symmetry and inversion near one
-/

namespace FourAnalysis.Inversion

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

variable {X : Type*} [AddCommGroup X] [Fintype X] {f : X → ℂ}
open scoped Classical

lemma near_centre (hf : Bounded f) (H : AddSubgroup (Space X))
    (hm : 99/100 ≤ 𝔼 u : H, ‖amp u.val f f‖ ^ 2) :
    centre H = ⊤ := by
  have hi := index_scale (centre H) ((pow_le_pow_left₀
    (by norm_num : (0 : ℝ) ≤ 99/100) hm 2).trans (centre_bound H hf hf))
  have he : (centre H).index < 2 := by
    by_contra! h
    have h' : (2 : ℝ) ≤ (centre H).index := by exact_mod_cast h
    linarith
  exact AddSubgroup.index_eq_one.mp (by have := (centre H).index_pos; omega)

private lemma reparametrize (H : AddSubgroup (Space X)) (i : X → H)
    (hi : Function.Bijective i) (hf : Bounded f)
    (hm : 99/100 ≤ 𝔼 x, ‖amp (i x).val f f‖ ^ 2) : centre H = ⊤ := by
  apply near_centre hf
  exact hm.trans_eq (Fintype.expect_bijective i hi _ (fun u : H => ‖amp u.val f f‖ ^ 2)
    (fun _ => rfl))

lemma near_symmetry (hf : Bounded f) (σ : X →+ AddChar X ℂ)
    (hm : 99/100 ≤ 𝔼 a, ‖amp (a,σ a) f f‖ ^ 2) :
    ∀ x y, σ x y = σ y x := by
  let a := (AddMonoidHom.id X).prod σ
  let H : AddSubgroup (Space X) := a.range
  let i : X → H := a.rangeRestrict
  have hi : Function.Bijective i :=
    ⟨fun _ _ h => congrArg (fun z : H => z.val.1) h, a.rangeRestrict_surjective⟩
  have hs := reparametrize H i hi hf hm
  intro x y
  have hy : i y ∈ centre H := by rw [hs]; exact AddSubgroup.mem_top _
  have he : σ x y * conj (σ y x) = 1 := hy (i x)
  apply mul_right_cancel₀ (show conj (σ y x) ≠ 0 by
    intro hz
    rw [hz, mul_zero] at he
    exact zero_ne_one he)
  rw [he, char_cancel]

lemma integrated_corr (σ : X →+ AddChar X ℂ)
    {q : X → ℂ} (hq : Quadratic q)
    (hd : ∀ x t, diff t q x = q t * conj (σ x t))
    (hs : ∀ x y, σ x y = σ y x) (t : X) :
    ‖amp (t,σ t) f f‖ = ‖corr (f*q) (f*q) t‖ := by
  have he : q t * amp (t,σ t) f f = corr (f*q) (f*q) t := by
    rw [amp, mul_expect, corr]
    refine expect_congr rfl (fun x _ => ?_)
    simp only [Pi.mul_apply, weyl, map_mul]
    rw [hs t x]
    calc
      _ = f (x+t) * conj (f x) * (q t * conj (σ x t)) := by ring
      _ = _ := by rw [← hd, diff]; ring
  rw [← he, norm_mul, hq.1, one_mul]

/-- Near the endpoint the correlation is at least the eighth power of
the norm, without using any additive-combinatorial input. -/
theorem near_inverse (hf : Bounded f) (hnear : 99/100 ≤ U3Power f) :
    ∃ u : X → ℂ, Quadratic u ∧ U3Power f ≤ ‖𝔼 x, f x * conj (u x)‖ := by
  obtain ⟨σ, hσ⟩ := near_additive hf hnear
  have hs := near_symmetry hf σ (hnear.trans hσ)
  obtain ⟨q, hq, hd⟩ := integrate σ hs
  have hfq : Bounded (f*q) := hf.mul hq.bounded
  obtain ⟨ξ, hξ⟩ := correlation_large (f := f*q) hfq
  obtain ⟨u, hu, he⟩ := freq_twisted f hq ξ
  refine ⟨u, hu, ?_⟩
  simp_rw [integrated_corr σ hq hd hs] at hσ
  rw [← he]
  exact (hσ.trans hξ).trans
    (pow_le_of_le_one (norm_nonneg _) (freq_bound hfq ξ) (by decide : 2 ≠ 0))

end
end FourAnalysis.Inversion
