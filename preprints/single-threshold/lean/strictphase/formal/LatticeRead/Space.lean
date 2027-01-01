import LatticeRead.Clock

/-! # The fixed density in the original space with either orientation -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace LatticeRead

section Orientation

open FlagRecovery.Barrier Heights Slices Recovery
open RowWalk Address Matrix
open Metric Projection Irreducible
variable {r : ℕ} {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p] {A : L → InvertibleMatrix (Fin r)}
    {h : ℝ} {m : L → ℤ}

def axes (r : ℕ) : Frame (Fin r) r := ⟨1,by simp⟩

lemma plain (x : Space (Fin r)) : (axes r).read x = x := by
  change ((1 : Matrix (Fin r) (Fin r) ℝ)ᵀ).toEuclideanLin x = x
  rw [transpose_one]
  change (Matrix.toLpLin 2 2 (1 : Matrix (Fin r) (Fin r) ℝ)) x = x
  rw [Matrix.toLpLin_apply,one_mulVec]

lemma det_abs (B : InvertibleMatrix (Fin r)) : 0 < |B.val.det| :=
  (axes r).jacobian_pos B |>.trans_eq (square_frame (Fintype.card_fin r).symm _ B)

lemma invert (B : InvertibleMatrix (Fin r)) : B.val.toEuclideanLin.det ≠ 0 := by
  rw [realize_det]
  exact abs_pos.mp (det_abs _)

variable [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))]

def original (A : L → InvertibleMatrix (Fin r)) (b : L → Space (Fin r)) (i : L) :
    Space (Fin r) ≃ᵐ Space (Fin r) :=
  ((A i).val.toEuclideanLin.equivOfDetNeZero (invert _)).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.trans
    (MeasurableEquiv.addRight (b i))

omit [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] in
lemma original_apply (A : L → InvertibleMatrix (Fin r)) (b : L → Space (Fin r))
    (i : L) (x : Space (Fin r)) : original A b i x = (A i).val.toEuclideanLin x + b i := rfl

omit [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] in
lemma original_map (ν : Measure (Space (Fin r))) [ν.IsAddHaarMeasure]
    (A : L → InvertibleMatrix (Fin r)) (b : L → Space (Fin r)) (i : L) :
    ν.map (original A b i) = ENNReal.ofReal |(A i).val.det|⁻¹ • ν := by
  ext E he
  rw [Measure.map_apply (MeasurableEquiv.measurable _) he,Measure.smul_apply,smul_eq_mul]
  change ν ((A i).val.toEuclideanLin ⁻¹' ((fun x ↦ x+b i) ⁻¹' E)) = _
  rw [ν.addHaar_preimage_linearMap (invert _),measure_preimage_add_right,abs_inv,realize_det]

omit [MeasurableSingletonClass L] [IsProbabilityMeasure p]
    [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))] in
lemma determinant (H : Arithmetic p A m h) (i : L) :
    |(A i).val.det| = p.real {i} * exp (m i*h) := by
  rw [← H.grid,step,exp_sub,exp_log (det_abs _),exp_log (H.pos _)]
  exact (mul_div_cancel₀ _ (H.pos _).ne').symm

end Orientation

section InPlace

open FlagRecovery.Barrier Heights Slices Recovery
open RowWalk Address Matrix
open Metric Projection Irreducible
variable {r : ℕ} {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p] {A : L → InvertibleMatrix (Fin r)}
    {h : ℝ} {m : L → ℤ}
variable [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))]
variable {ρ : ℝ} (hρ : 0 ≤ ρ) (hh : ρ < 1/2)
    (hA : ∀ i x, ‖(A i).val.toEuclideanLin x‖ ≤ ρ * ‖x‖)

include hρ hh hA

omit [MeasurableSpace L] [MeasurableSingletonClass L] in
lemma affine_trap (b : L → Space (Fin r)) :
    Trap (fun _ : Unit × ℝ ↦ fun i ↦ ⇑(original A b i))
      (closedBall 0 (radius ρ b)) ρ := by
  have hl : ρ < 1 := by linarith
  refine ⟨isCompact_closedBall _ _,⟨0,mem_closedBall_self (radius_nn hl _)⟩,
    fun _ i ↦ (A i).val.toEuclideanLin.continuous_of_finiteDimensional.add continuous_const,
    ?_,hρ,hl,?_⟩
  · intro s i x hx
    rw [mem_closedBall,dist_zero_right] at hx ⊢
    rw [original_apply]
    exact (norm_add_le _ _).trans ((add_le_add (hA i x) le_rfl).trans (enclosed hρ hl b i hx))
  intro s i x _ y _
  exact affine_dist b hA i x y

omit [MeasurableSpace L] [MeasurableSingletonClass L] in
lemma letter (b : L → Space (Fin r)) (i : L) (ω : ℕ → L) :
    position A b (axes r) (Address.prepend i ω) =
      original A b i (position A b (axes r) ω) := by
  have he := coding_rule hρ (by linarith : ρ < 1) (affine_dist b hA)
    (fun i ↦ (A i).val.toEuclideanLin.continuous_of_finiteDimensional.add continuous_const)
  rw [position,position,plain,plain,he]
  rfl

end InPlace

section SingleLaw

open FlagRecovery.Barrier Heights Slices Recovery
open RowWalk Address Matrix
open Metric Projection Irreducible
variable {r : ℕ} {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p] {A : L → InvertibleMatrix (Fin r)}
    {h : ℝ} {m : L → ℤ}
variable [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))]
variable {ρ : ℝ} (hρ : 0 ≤ ρ) (hh : ρ < 1/2)
    (hA : ∀ i x, ‖(A i).val.toEuclideanLin x‖ ≤ ρ * ‖x‖)
open BranchLaw
variable {D : Clock (flat p A) Prod.snd}
    {σ : ℕ → Unit × ℝ → Measure (ℕ → L)}
    (R : ∀ n : ℕ, Law (flat p A) Prod.snd D.M D.D (n:ℝ) (σ n))
    (ν : Measure (Space (Fin r))) [ν.IsAddHaarMeasure]
    (H : Arithmetic p A m h)

include hρ hh hA R

lemma direct_tower (b : L → Space (Fin r)) :
    Tower D (fun _ : Unit ↦ fun i ↦ ⇑(original A b i))
      (closedBall 0 (radius ρ b))
      (fun n s ↦ (σ n s).map (position A b (axes r))) := by
  have hl : ρ < 1 := by linarith
  have ht := affine_trap hρ hh hA b
  intro n
  exact Heights.image (Y := fun _ ↦ position A b (axes r))
    (A := fun _ i ↦ ⇑(original A b i)) (R n)
    (fun _ ↦ position_meas hρ hl hA b _) (fun _ i ↦ (original A b i).measurable)
    ht.compact.measurableSet (fun _ ↦ position_bound hρ hl hA b _) (fun _ ↦ letter hρ hh hA b)

include H in
set_option maxHeartbeats 500000 in
theorem fixed_law (b : L → Space (Fin r)) (hx : Valid p A ρ ν (replay σ) (axes r) b) :
    let G := totalAt ν (replay σ) A (axes r) b
    ∀ᵐ y ∂ν, G y = ∑ i, exp (-(m i*h)) * G ((original A b i).symm y) := by
  let U := layersAt ν (replay σ) A (axes r) b
  have he := BranchLaw.balance (A := fun _ : Unit ↦ fun i ↦ ⇑(original A b i))
    (G := fun _ ↦ U) (T := affine_trap hρ hh hA b) (direct_tower hρ hh hA R b) ()
    (original A b) (fun i ↦ |(A i).val.det|) (fun _ ↦ rfl) (original_map ν A b)
    hx.represents (fun _ ↦ hx.represents)
  filter_upwards [he,finite_density hx.layers] with x h₁ h₂
  have he' := from_ennreal (f := fun _ ↦ totalDensity U) (e := original A b) (x := x)
    H.pos (fun i ↦ det_abs (A i)) h₂ h₁
  refine he'.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  apply congrArg (fun z ↦ z * (totalDensity U ((original A b i).symm x)).toReal)
  rw [determinant H,exp_neg]
  have hi := H.pos i
  field_simp

end SingleLaw

end LatticeRead
end
