import ConditionalPowers.OriginalReturnGenerators
import ConditionalPowers.OriginalReturnAffine

/-! The rotations below are the actual linear parts with the contraction
removed separately on each arm. This works even for partial words which
have not reached the common clock. -/

noncomputable section
open Set Real
namespace ConditionalPowers.OriginalReturnClass
open OriginalSourceFamilies OriginalReturnWords OriginalReturnGeometry

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Base F)

abbrev Rotation := Space S ≃ₗᵢ[ℝ] Space S

def normalized (w : Words S.A) : Space S →L[ℝ] Space S :=
  ContinuousLinearMap.pi fun i => exp (elapsed S.d w i) •
    ((lin (S.L i) (w i)).comp (ContinuousLinearMap.proj i))

theorem normalized_i (w : Words S.A) (x : Space S) (i : S.J) :
    normalized S w x i = exp (elapsed S.d w i) • lin (S.L i) (w i) (x i) := rfl

theorem normalized_norm (w : Words S.A) (x : Space S) : ‖normalized S w x‖ = ‖x‖ := by
  have h (i : S.J) : ‖normalized S w x i‖ = ‖x i‖ := by
    change ‖exp (elapsed S.d w i) • linear S w x i‖ = _
    rw [norm_smul,Real.norm_of_nonneg (exp_pos _).le,linear_i,←mul_assoc,←exp_add,
      add_neg_cancel,exp_zero,one_mul]
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      (h i).trans_le (norm_le_pi_norm _ _)
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i =>
      (h i).symm.trans_le (norm_le_pi_norm _ _)

def rotation (w : Words S.A) : Rotation S := by
  have inj : Function.Injective (normalized S w) := by
    intro x y e
    have h := normalized_norm S w (x-y)
    rw [map_sub,e,sub_self,norm_zero] at h
    exact sub_eq_zero.mp (norm_eq_zero.mp h.symm)
  exact ⟨(equiv (normalized S w) inj).toLinearEquiv,normalized_norm S w⟩

theorem lin_join {A V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : A → V →L[ℝ] V) (p r : List A) (x : V) :
    lin L (p++r) x = lin L p (lin L r x) := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    simp only [List.cons_append,lin,ContinuousLinearMap.comp_apply,ih]

theorem rotation_prod (p r : Words S.A) :
    rotation S (join p r) = rotation S p * rotation S r := by
  apply LinearIsometryEquiv.ext
  intro x
  change normalized S (join p r) x = normalized S p (normalized S r x)
  funext i
  rw [normalized_i,normalized_i,normalized_i,elapsed_join,exp_add,map_smul,mul_smul]
  exact congrArg (fun z => exp (elapsed S.d p i) • exp (elapsed S.d r i) • z)
    (lin_join _ _ _ _)

theorem rotation_apply (w : Block S) (x : Space S) :
    rotation S w.letters x = exp w.time • linear S w.letters x := by
  change normalized S w.letters x = _
  funext i
  rw [normalized_i,w.sync]
  rfl

end ConditionalPowers.OriginalReturnClass
