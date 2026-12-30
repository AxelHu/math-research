module

public import CommutingLifts.NestedIdealsSelections

/-!
# One change of evaluation raises the coefficient-ideal order

Two substitutions agree on the coefficients and differ by elements
of the extended ideal I on the variables. On a polynomial with
coefficients in I^h, the substitutions therefore agree modulo the
extension of I^(h+1). This works for partial as well as full
evaluation of the selected points.
-/

@[expose] public section

namespace CommutingLifts.NestedIdeals
noncomputable section

open MvPolynomial Finset
open scoped Classical

variable {ι R : Type*} [CommRing R]

section
variable {A B : Type*} [CommRing A] [CommRing B] {σ : Type*}
    (j : A →+* B) (I : Ideal A) (f g : MvPolynomial σ A →+* B)
    (hf : ∀ a, f (C a) = j a) (hg : ∀ a, g (C a) = j a)
    (hx : ∀ t, f (X t) - g (X t) ∈ Ideal.map j I)

include hf hg hx in
private theorem substitutions_agree (P : MvPolynomial σ A) :
    f P - g P ∈ Ideal.map j I := by
  let π := Ideal.Quotient.mk (Ideal.map j I)
  have he : π.comp f = π.comp g := by
    apply MvPolynomial.ringHom_ext
    · intro a
      rw [RingHom.comp_apply,RingHom.comp_apply,hf,hg]
    · exact fun t => Ideal.Quotient.eq.mpr (hx t)
  exact Ideal.Quotient.eq.mp (RingHom.congr_fun he P)

include hf hg hx in
theorem difference_step {h : ℕ} {P : MvPolynomial σ A}
    (hp : P ∈ Ideal.map C (I ^ h)) :
    f P - g P ∈ Ideal.map j (I ^ (h+1)) := by
  have hi : Ideal.map (C : A →+* MvPolynomial σ A) (I ^ h) ≤
      Ideal.comap f (Ideal.map j (I ^ h)) := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    change f (C a) ∈ Ideal.map j (I ^ h)
    rw [hf]
    exact Ideal.mem_map_of_mem j ha
  change P ∈ Submodule.span (MvPolynomial σ A) (C '' (↑(I ^ h) : Set A)) at hp
  induction hp using Submodule.span_induction with
  | mem _ ha =>
    obtain ⟨a,_,rfl⟩ := ha
    rw [hf,hg,sub_self]
    exact Ideal.zero_mem _
  | zero =>
    rw [map_zero,map_zero,sub_zero]
    exact Ideal.zero_mem _
  | add a b _ _ ha hb =>
    rw [map_add,map_add,add_sub_add_comm]
    exact Ideal.add_mem _ ha hb
  | smul a b hb ih =>
    rw [smul_eq_mul,map_mul,map_mul]
    have he : f a * f b - g a * g b =
        f b * (f a - g a) + g a * (f b - g b) := by
      rw [mul_sub,mul_sub,mul_comm (f b) (f a),mul_comm (f b) (g a),
        sub_add_sub_cancel]
    rw [he]
    apply Ideal.add_mem
    · rw [pow_succ,Ideal.map_mul]
      exact Ideal.mul_mem_mul (show f b ∈ Ideal.map j (I ^ h) from hi hb)
        (substitutions_agree j I f g hf hg hx a)
    · exact Ideal.mul_mem_left _ _ ih

end

/-- A single variable of either kind changes by an element of Iᵢⱼ. -/
theorem variable_switch (i j k : ι) (b : Bool) :
    coordinate k b - coordinate (Equiv.swap i j k) b ∈ pairIdeal i j R := by
  have h : coordinate i b - coordinate j b ∈ pairIdeal i j R := by
    cases b
    · exact pair_x i j
    · exact pair_y i j
  rw [Equiv.swap_apply_def]
  split_ifs with hk hl
  · exact hk.symm ▸ h
  · rw [hl,← neg_sub]
    exact (pairIdeal i j R).neg_mem h
  · rw [sub_self]
    exact Ideal.zero_mem _

end
end CommutingLifts.NestedIdeals
