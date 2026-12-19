import MovingExceptions.PairChart
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Constructions.Pi

/-! Families of parameters giving null images. Two constructions:
all rows ignore a block of variables, or one combination does. -/
noncomputable section
namespace MovingExceptions.Fixed
open Module Set MeasureTheory
open scoped ENNReal

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

variable {X : Type*} {k : ℕ} (A : W →ₗ[ℝ] (X → ℝ)) (K : Set X)

def rows (a : Fin k → W) (x : X) (i : Fin k) : ℝ := A (a i) x

def exceptional (k : ℕ) : Set (Fin k → W) := {a | volume (rows A a '' K) = 0}

def shear (r : ℝ) (z : Fin 2 → ℝ) : Fin 2 → ℝ := ![z 0,r * z 0 + z 1]

theorem shear_diff (r : ℝ) : Differentiable ℝ (shear r) := by
  apply differentiable_pi.mpr
  intro i
  fin_cases i <;> simp [shear] <;> fun_prop

omit [FiniteDimensional ℝ W] in
theorem exceptional_pair (U : Submodule ℝ W)
    (h : ∀ f : U, volume (A f.val '' K) = 0) (p : Chart U) :
    pair U p ∈ exceptional A K 2 := by
  let Z := {z : Fin 2 → ℝ | z 1 ∈ A p.2.2.val '' K}
  have hZ : volume Z = 0 :=
    Measure.pi_eval_preimage_null (fun _ : Fin 2 => (volume : Measure ℝ)) (i := 1) (h p.2.2)
  apply measure_mono_null _
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (shear_diff p.2.1).differentiableOn hZ)
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨![A p.1 x,A p.2.2.val x],⟨x,hx,rfl⟩,?_⟩
  funext i
  fin_cases i <;> simp [rows,pair,shear]

theorem one_combination (U : Submodule ℝ W) (hu : U ≠ ⊤)
    (h : ∀ f : U, volume (A f.val '' K) = 0) :
    dimH (Set.univ : Set (Fin 2 → W)) ≤
      dimH (exceptional A K 2) + ↑(finrank ℝ W - finrank ℝ U - 1) := by
  have hi : Set.range (pair U) ⊆ exceptional A K 2 := by
    rintro _ ⟨p,rfl⟩
    exact exceptional_pair A K U h p
  have hd := dimH_mono hi
  rw [pair_dimension U hu] at hd
  rw [Real.dimH_univ_eq_finrank,Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  refine le_trans ?_ (add_le_add_left hd _)
  have he := Submodule.finrank_lt hu
  exact_mod_cast (show 2 * finrank ℝ W ≤ finrank ℝ W + 1 + finrank ℝ U +
    (finrank ℝ W - finrank ℝ U - 1) by omega)

theorem all_combinations (U : Submodule ℝ W)
    (h : ∀ a : Fin k → U, volume (rows A (fun i => (a i).val) '' K) = 0) :
    dimH (Set.univ : Set (Fin k → W)) ≤
      dimH (exceptional A K k) + ↑(k * (finrank ℝ W - finrank ℝ U)) := by
  let ι : (Fin k → U) → Fin k → W := fun a i => (a i).val
  have hi : Isometry ι := by
    intro x y
    simp only [edist_pi_def,ι,Subtype.edist_eq]
  have hsub : ι '' Set.univ ⊆ exceptional A K k := by
    rintro _ ⟨a,_,rfl⟩
    exact h a
  have hd := dimH_mono hsub
  rw [hi.dimH_image] at hd
  erw [Real.dimH_univ_eq_finrank (Fin k → U),Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hd
  rw [Real.dimH_univ_eq_finrank,Module.finrank_pi_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul]
  refine le_trans ?_ (add_le_add_left hd _)
  exact_mod_cast (show k * finrank ℝ W ≤ k * finrank ℝ U + k * (finrank ℝ W - finrank ℝ U) by
    rw [← Nat.mul_add,Nat.add_sub_of_le U.finrank_le])

end MovingExceptions.Fixed
