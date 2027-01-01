import BranchLaw.Words

/-! # Diameters of projected cylinders at rank one -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace BranchLaw
open FlagRecovery.Barrier Heights Slices Recovery
open scoped BoundedContinuousFunction

section Lengths

open RowWalk Address Matrix
variable {I : Type*} [Fintype I] [LinearOrder I]
    {L : Type*} [Fintype L] {A : L → InvertibleMatrix I}
    {ω : ℕ → L} {n : ℕ} {w : Word L n}
    [MeasurableSpace (Space (Fin 1))] [BorelSpace (Space (Fin 1))]
    {b : L → Space I}

omit [MeasurableSpace (Space (Fin 1))] [BorelSpace (Space (Fin 1))] [Fintype L] in
lemma scalar (X : Frame I 1) (A : L → InvertibleMatrix I) (i : L) (x : Space (Fin 1)) :
    contraction A X i x = X.jacobian (A i) • x := by
  have he : X.stretch (A i) = X.jacobian (A i) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext j k
    rw [X.stretch_eq,Matrix.det_fin_one,Subsingleton.elim j 0,Subsingleton.elim k 0]
    simp
  rw [contraction,he,map_smul,realize_one]
  rfl

omit [Fintype L] in
lemma line_scale (X : Frame I 1) (i : L) (y z : Space (Fin 1)) :
    dist (branch A b X i y) (branch A b X i z) =
      X.jacobian (A i) * dist y z := by
  rw [on_branch,on_branch,localMap,localMap,dist_add_right,dist_eq_norm,
    ← map_sub,scalar,norm_smul,Real.norm_of_nonneg (X.jacobian_pos _).le,dist_eq_norm]

omit [Fintype L] in
lemma line_word (X : Frame I 1) (w : Word L n) (y z : Space (Fin 1)) :
    dist (through A b X w y) (through A b X w z) =
      X.jacobian (matrices A w) * dist y z := by
  induction n generalizing X with
  | zero =>
    rw [through,matrices,X.jacobian_eq,pull_one,LinearMap.id_apply,X.unit,one_mul]
    rfl
  | succ n ih =>
    rw [through,MeasurableEquiv.trans_apply,MeasurableEquiv.trans_apply,line_scale,
      ih,matrices,X.split,mul_assoc]
    rfl

end Lengths

section Shrink

open RowWalk Address Matrix
variable {I : Type*} [Fintype I] [LinearOrder I]
    {L : Type*} [Fintype L] {A : L → InvertibleMatrix I}
    {ω : ℕ → L} {n : ℕ} {w : Word L n}
    [MeasurableSpace (Space (Fin 1))] [BorelSpace (Space (Fin 1))]
    {b : L → Space I}
open Metric
variable {ρ : ℝ} (hρ : 0 ≤ ρ) (hl : ρ < 1)
    (ha : ∀ i x, ‖(A i).val.toEuclideanLin x‖ ≤ ρ * ‖x‖)

include ha in
omit [Fintype L] [MeasurableSpace (Space (Fin 1))] [BorelSpace (Space (Fin 1))] in
lemma jac_le (X : Frame I 1) (i : L) : X.jacobian (A i) ≤ ρ := by
  obtain ⟨x,hx⟩ := exists_ne (0 : Space (Fin 1))
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr hx)
  simpa only [scalar,norm_smul,Real.norm_of_nonneg (X.jacobian_pos _).le] using
    contraction_bound ha X i x

include ha in
omit [Fintype L] [MeasurableSpace (Space (Fin 1))] [BorelSpace (Space (Fin 1))] in
lemma word_le (X : Frame I 1) (w : Word L n) :
    X.jacobian (matrices A w) ≤ ρ^n := by
  induction n generalizing X with
  | zero =>
    rw [matrices,X.jacobian_eq,pull_one,LinearMap.id_apply,X.unit,pow_zero]
  | succ n ih =>
    rw [matrices,X.split,pow_succ']
    exact mul_le_mul (jac_le ha X _) (ih _ _) (Frame.jacobian_pos _ _).le
      ((X.jacobian_pos _).le.trans (jac_le ha X (w 0)))

def width (ρ : ℝ) (b : L → Space I) := 1 + 2*radius ρ b

include hl in
omit [LinearOrder I] [MeasurableSpace (Space (Fin 1))] [BorelSpace (Space (Fin 1))] in
lemma width_pos (b : L → Space I) : 0 < width ρ b :=
  add_pos_of_pos_of_nonneg one_pos (mul_nonneg (by norm_num) (radius_nn hl b))

include ha hl hρ in
theorem thin_image (X : Frame I 1) (hw : ω ∈ box w)
    (y : Space (Fin 1)) (hy : y ∈ range (position A b (follow A X w))) :
    dist (through A b X w y) (position A b X ω) ≤ X.jacobian (matrices A w) * width ρ b := by
  obtain ⟨τ,rfl⟩ := hy
  rw [tail_position hρ hl ha X hw,line_word]
  apply mul_le_mul_of_nonneg_left _ (X.jacobian_pos _).le
  have hm := fun z ↦ mem_closedBall.mp (position_bound hρ hl ha b (follow A X w) z)
  refine (dist_triangle _ 0 _).trans ?_
  rw [dist_comm 0]
  unfold width
  linarith only [hm τ,hm (Slices.shifted n ω)]

end Shrink

end BranchLaw
end
