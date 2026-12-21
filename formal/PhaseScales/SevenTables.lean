import PhaseScales.Seven
import PhaseDetection.Moments

/-!
# Encoding the seven-site matching tables

Coordinates use zero-based indices. The two middle coefficients of a
binary cubic are x₁ and x₂. Each readout has two participating permutations.
-/

namespace PhaseScales.Seven

open Matrix Module LinearMap Finset PhaseDetection PhaseDetection.Refinement

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {I : Type*}

abbrev Cubic (p : ℕ) := Fin 4 → ZMod p

noncomputable def readout (p : ℕ) [Fact p.Prime] (j : Fin 7) : Cubic p →ₗ[ZMod p] ZMod p :=
  dotDual (ZMod p) (Fin 4) (fun r => ↑(coeff j r))

theorem readout_apply (j : Fin 7) (x : Cubic p) :
    readout p j x = ∑ r, (coeff j r : ZMod p) * x r := by
  rw [readout, dotDual_apply, dotProduct_comm]
  rfl

/-- The twisted middle-coefficient quadratic form. -/
noncomputable def twist (t : ZMod p) : QuadraticForm (ZMod p) (Cubic p) :=
  QuadraticMap.linMulLin (LinearMap.proj 1) (LinearMap.proj 1) +
    t • QuadraticMap.linMulLin (LinearMap.proj 2) (LinearMap.proj 2)

theorem twist_apply (x : Cubic p) : twist t x = x 1 ^ 2 + t * x 2 ^ 2 := by
  rw [pow_two, pow_two]
  rfl

def unpack (I : Type*) (p : ℕ) : (Vars I → ZMod p) ≃ Tables I (Cubic p) where
  toFun x := (fun i r => x (.inl i, r), fun i r => x (.inr i, r))
  invFun z := fun x => Sum.elim z.1 z.2 x.1 x.2
  left_inv _ := by funext v; rcases v with ⟨i,r⟩; cases i <;> rfl
  right_inv _ := rfl

variable [DecidableEq I] [Fintype I]

theorem entry_value (ht : t ^ 2 = 2) (a b : I) (j : Fin 7) (x : Vars I → ZMod p) :
    ∑ y, reduceTwo ht (entry a b j y) * x y =
      readout p j ((unpack I p x).1 a) - readout p j ((unpack I p x).2 b) := by
  rw [Fintype.sum_prod_type, Fintype.sum_sum_type, readout_apply, readout_apply]
  simp [entry, apply_ite, ite_mul, unpack, Finset.sum_neg_distrib, sub_eq_add_neg]

theorem match_iff (ht : t ^ 2 = 2) (π τ : Fin 7 → Equiv.Perm I) (x : Vars I → ZMod p) :
    spec ht (constraints π τ) *ᵥ x = 0 ↔
      Match (readout p) π τ (unpack I p x).1 (unpack I p x).2 := by
  have h₁ (j : Fin 7) (i : I) :
      (spec ht (constraints π τ) *ᵥ x) (j,.inl i) =
        readout p j ((unpack I p x).1 (π j i)) - readout p j ((unpack I p x).2 i) :=
    entry_value ht (π j i) i j x
  have h₂ (j : Fin 7) (i : I) :
      (spec ht (constraints π τ) *ᵥ x) (j,.inr i) =
        readout p j ((unpack I p x).1 (τ j i)) - readout p j ((unpack I p x).2 i) :=
    entry_value ht (τ j i) i j x
  constructor
  · intro h j i
    have hl := h₁ j i
    have hr := h₂ j i
    rw [h, Pi.zero_apply, eq_comm, sub_eq_zero] at hl hr
    exact ⟨hl.symm, hr.symm⟩
  · intro h
    funext q
    rcases q with ⟨j,i | i⟩
    · rw [h₁, Pi.zero_apply, sub_eq_zero]
      exact (h j i).1.symm
    · rw [h₂, Pi.zero_apply, sub_eq_zero]
      exact (h j i).2.symm

/-- The parametrization is bijective, even for an empty copy set. -/
noncomputable def matchEquiv (ht : t ^ 2 = 2) (π τ : Fin 7 → Equiv.Perm I) :
    {x : Vars I → ZMod p // spec ht (constraints π τ) *ᵥ x = 0} ≃
      {z : Tables I (Cubic p) // Match (readout p) π τ z.1 z.2} :=
  (unpack I p).subtypeEquiv (match_iff ht π τ)

omit [DecidableEq I] [Fintype I] in
theorem coeff_value (ht : t ^ 2 = 2) (x : Cubic p) :
    ∑ r, x r * (reduceTwo ht (phaseCoeff r) * x r) = twist t x := by
  rw [twist_apply, Fin.sum_univ_four]
  have h : reduceTwo ht ⟨0,1⟩ = t := by simp [reduceTwo_apply]
  simp [phaseCoeff, h]
  ring

theorem phase_value (ht : t ^ 2 = 2) (x : Vars I → ZMod p) :
    x ⬝ᵥ spec ht (phase I) *ᵥ x = defect (twist t) (unpack I p x).1 (unpack I p x).2 := by
  unfold spec phase dotProduct
  rw [diagonal_map (map_zero _), Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp only [mulVec_diagonal, signedCoeff, Sum.elim_inl, Sum.elim_inr, map_neg, neg_mul, mul_neg,
    sum_neg_distrib, defect, sub_eq_add_neg]
  congr 1
  · exact sum_congr rfl fun i _ => coeff_value ht ((unpack I p x).1 i)
  · exact congrArg Neg.neg (sum_congr rfl fun i _ => coeff_value ht ((unpack I p x).2 i))

end PhaseScales.Seven
