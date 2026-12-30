module

public import FourAnalysis.Weyl

@[expose] public section

/-!
# The elementary commutator bound

Squaring the tensor average kills exactly the non-radical shifts.
This gives the symmetry step without spectral decomposition.
-/

namespace FourAnalysis.Inversion

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

variable {X : Type*} [AddCommGroup X] [Fintype X]
open scoped Classical

omit [Fintype X] in
lemma skew_add_right (u v w : Space X) :
    skew u (v+w) = skew u v * skew u w := by
  simp only [skew, Prod.fst_add, Prod.snd_add, AddChar.map_add_eq_mul, AddChar.add_apply, map_mul]
  ring

omit [Fintype X] in
lemma skew_add_left (u v w : Space X) :
    skew (u+v) w = skew u w * skew v w := by
  simp only [skew, Prod.fst_add, Prod.snd_add, AddChar.map_add_eq_mul, AddChar.add_apply, map_mul]
  ring

def centre (H : AddSubgroup (Space X)) : AddSubgroup H where
  carrier := {v | ∀ u : H, skew u.val v.val = 1}
  zero_mem' := by
    intro u
    simp [skew]
  add_mem' := by
    intro u v hu hv w
    rw [AddSubgroup.coe_add, skew_add_right, hu w, hv w, one_mul]
  neg_mem' := by
    intro u hu v
    have h := skew_add_right v.val u.val (-u.val)
    rw [add_neg_cancel, hu v, one_mul] at h
    simpa [skew] using h.symm

def inclusion (H : AddSubgroup (Space X)) : centre H →+ Space X :=
  H.subtype.comp (centre H).subtype

omit [Fintype X] in
lemma isotropic (H : AddSubgroup (Space X)) (u v : centre H) :
    skew (inclusion H u) (inclusion H v) = 1 := v.property u.val

lemma mean_skew (H : AddSubgroup (Space X)) (v : H) :
    (𝔼 u : H, conj (skew u.val v.val)) = if v ∈ centre H then 1 else 0 := by
  by_cases hv : v ∈ centre H
  · rw [ite_eq_left hv]
    change ∀ u : H, skew u.val v.val = 1 at hv
    simp only [hv, map_one, Fintype.expect_const]
  rw [ite_eq_right hv, ← mean_conj]
  change ¬ ∀ u : H, skew u.val v.val = 1 at hv
  obtain ⟨w, hw⟩ := not_forall.mp hv
  have he := mean_shift (fun u : H => skew u.val v.val) w
  simp only [AddSubgroup.coe_add, skew_add_left, ← expect_mul] at he
  have hz : (𝔼 u : H, skew u.val v.val) = 0 := by
    by_contra hn
    exact hw (mul_left_cancel₀ hn (he.trans (mul_one _).symm))
  rw [hz, map_zero]

lemma tensor_square (H : AddSubgroup (Space X)) (F : X × X → ℂ) :
    (𝔼 z, ‖𝔼 u : H, tensor u.val F z‖ ^ 2) =
      (𝔼 v : H, (if v ∈ centre H then (1 : ℂ) else 0) *
        𝔼 z, tensor v.val F z * conj (F z)).re := by
  have step (z : X × X) :
      ‖𝔼 u : H, tensor u.val F z‖ ^ 2 =
        (𝔼 v : H, 𝔼 u : H, tensor (u.val+v.val) F z * conj (tensor u.val F z)).re := by
    rw [norm_mean_sq_eq, expect_comm, expect_comm (f := fun (v u : H) =>
      tensor (u.val+v.val) F z * conj (tensor u.val F z))]
    congr 1
    refine expect_congr rfl (fun u _ => ?_)
    rw [← mean_shift (fun v : H => tensor v.val F z * conj (tensor u.val F z)) u]
    simp only [AddSubgroup.coe_add, add_comm _ u.val]
  simp_rw [step, ← mean_re]
  congr 1
  rw [expect_comm]
  refine expect_congr rfl (fun v _ => ?_)
  rw [expect_comm]
  simp_rw [tensor_gram, ← expect_mul, mean_skew]

lemma tensor_bound (H : AddSubgroup (Space X))
    {F : X × X → ℂ} (hF : Bounded F) :
    (𝔼 z, ‖𝔼 u : H, tensor u.val F z‖ ^ 2) ≤
      (Fintype.card (centre H) : ℝ) / Fintype.card H := by
  rw [tensor_square, mean_re]
  calc
    _ ≤ 𝔼 v : H, if v ∈ centre H then (1 : ℝ) else 0 := by
      refine expect_le_expect (fun v _ => ?_)
      by_cases hv : v ∈ centre H
      · rw [ite_eq_left hv, ite_eq_left hv, one_mul]
        exact (Complex.re_le_norm _).trans (((tensor_bounded v.val hF).mul hF.conj).mean)
      · rw [ite_eq_right hv, ite_eq_right hv, zero_mul, Complex.zero_re]
    _ = _ := by
      rw [Fintype.expect_eq_sum_div_card]
      have he : Fintype.card (centre H) = (univ.filter (fun v : H => v ∈ centre H)).card :=
        Fintype.card_subtype _
      rw [he, card_filter]
      simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

/-- Large matrix coefficients force a large radical. -/
theorem centre_bound (H : AddSubgroup (Space X))
    {f g : X → ℂ} (hf : Bounded f) (hg : Bounded g) :
    (𝔼 u : H, ‖amp u.val f g‖ ^ 2) ^ 2 ≤ (Fintype.card (centre H) : ℝ) / Fintype.card H := by
  have he : (𝔼 u : H, ‖amp u.val f g‖ ^ 2) =
      (𝔼 z, conj (outer g f z) * 𝔼 u : H, tensor u.val (outer f g) z).re := by
    simp_rw [mul_expect]
    rw [expect_comm, mean_re]
    refine expect_congr rfl (fun u _ => ?_)
    simp_rw [mul_comm (conj (outer g f _)), tensor_coeff, Complex.ofReal_re]
  rw [he, ← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2).trans ?_
  exact (mul_mean_sq (outer_bounded hg hf).conj _).trans (tensor_bound H (outer_bounded hf hg))

end
end FourAnalysis.Inversion
