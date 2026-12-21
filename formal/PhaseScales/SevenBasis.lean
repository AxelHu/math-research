import PhaseScales.SevenCoordinates

/-!
# The three middle monomials give coordinates on the local quotient

The linear equivalence below uses the ordered basis x₁², 2x₁x₂, x₂².
In particular the two conjugate phases give independent classes.
-/

namespace PhaseScales.Seven

open PhaseDetection PhaseDetection.MDS

variable {p : ℕ} [Fact p.Prime]

noncomputable def middleMap (p : ℕ) [Fact p.Prime] :
    (Fin 3 → ZMod p) →ₗ[ZMod p] QuadraticForm (ZMod p) (Cubic p) where
  toFun v := middle (v 0) (v 1) (v 2)
  map_add' v w := by
    ext x
    simp only [Pi.add_apply, middle_apply, QuadraticMap.add_apply]
    ring
  map_smul' r v := by
    ext x
    simp only [Pi.smul_apply, middle_apply, QuadraticMap.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

noncomputable def middleEquiv (hp : 5 < p) :
    (Fin 3 → ZMod p) ≃ₗ[ZMod p] (QuadraticForm (ZMod p) (Cubic p) ⧸ squareSpace (readout p)) := by
  let f := (squareSpace (readout p)).mkQ.comp (middleMap p)
  have hi : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    change (squareSpace (readout p)).mkQ (middle (v 0) (v 1) (v 2)) = 0 at hv
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, middle_local_iff hp] at hv
    funext i
    fin_cases i
    · exact hv.1
    · exact hv.2.1
    · exact hv.2.2
  apply LinearEquiv.ofBijective f
  obtain ⟨_,_,⟨e⟩⟩ := (full hp).quadratic_coordinates (odd_char hp)
  letI : Module.Finite (ZMod p) (QuadraticForm (ZMod p) (Cubic p)) :=
    Module.Finite.of_injective e.toLinearMap e.injective
  refine ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).mp hi⟩
  rw [Module.finrank_pi, Fintype.card_fin,(detection hp).2.1]

theorem middleEquiv_apply (hp : 5 < p) (v : Fin 3 → ZMod p) :
    middleEquiv hp v = (squareSpace (readout p)).mkQ (middle (v 0) (v 1) (v 2)) := rfl

theorem pair_independent (hp : 5 < p) {t : ZMod p} (ht : t ^ 2 = 2) (a b : ZMod p) :
    a • twist t + b • twist (-t) ∈ squareSpace (readout p) ↔ a = 0 ∧ b = 0 := by
  have he : a • twist t + b • twist (-t) = middle (a+b) 0 (t*(a-b)) := by
    ext x
    simp only [QuadraticMap.add_apply, QuadraticMap.smul_apply, twist_apply, middle_apply,
      smul_eq_mul]
    ring
  rw [he,middle_local_iff hp]
  have h₂ := Ring.two_ne_zero (odd_char hp)
  have hn : t ≠ 0 := by rintro rfl; rw [zero_pow (by decide)] at ht; exact h₂ ht.symm
  constructor
  · rintro ⟨hs,_,hd⟩
    have hab := sub_eq_zero.mp ((mul_eq_zero.mp hd).resolve_left hn)
    rw [hab,← two_mul] at hs
    have hb := (mul_eq_zero.mp hs).resolve_left h₂
    exact ⟨hab.trans hb,hb⟩
  · rintro ⟨rfl,rfl⟩
    simp

end PhaseScales.Seven
