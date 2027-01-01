import Interaction.Transfer

/-! # Applying the estimates to all first letters -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Interaction
open FlagRecovery.Barrier Heights Slices Recovery
open scoped BoundedContinuousFunction
open Metric

section Lift

open RowWalk Address Matrix BranchLaw
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ} {L : Type*} [Fintype L]
    {A : L → InvertibleMatrix I} {ρ : ℝ}
    [MeasurableSpace (Space I)] [BorelSpace (Space I)]
    [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))]
    (μ : Measure (L → Space I)) [μ.IsAddHaarMeasure]
    (ν : Measure (Space (Fin r))) [ν.IsAddHaarMeasure]
    [MeasurableSpace L] [MeasurableSingletonClass L] {p : Measure L} [IsProbabilityMeasure p]
    {σ : ℕ → Frame I r × ℝ → Measure (ℕ → L)}
    (hρ : 0 ≤ ρ) (hl : ρ < 1)
    (hA : ∀ i x, ‖(A i).val.toEuclideanLin x‖ ≤ ρ * ‖x‖)
    (hp : ∀ i, 0 < p.real {i})

def paid (p : Measure L) (A : L → InvertibleMatrix I)
    (σ : ℕ → Frame I r × ℝ → Measure (ℕ → L)) (X : Frame I r) (m : ℕ) (i : L) :=
  ENNReal.ofReal (p.real {i}) • σ m (update A X i,0)

def short (ν : Measure (Space (Fin r))) (p : Measure L) (A : L → InvertibleMatrix I)
    (σ : ℕ → Frame I r × ℝ → Measure (ℕ → L)) (X : Frame I r)
    (b : L → Space I) (m : ℕ) (i : L) :=
  place (p.real {i}) (X.jacobian (A i)) (branch A b X i)
    (level (layersAt ν σ A (update A X i) b) m)

def lifted (ν : Measure (Space (Fin r))) (p : Measure L) (A : L → InvertibleMatrix I)
    (σ : ℕ → Frame I r × ℝ → Measure (ℕ → L)) (X : Frame I r)
    (b : L → Space I) (m : ℕ) (i : L) :=
  carried (p.real {i}) (X.jacobian (A i)) (branch A b X i)
    (layersAt ν σ A (update A X i) b m)

include hρ hl hA hp in
omit [μ.IsAddHaarMeasure] [MeasurableSpace (Space I)] [BorelSpace (Space I)] in
lemma paid_law (X : Frame I r) (b : L → Space I) (m : ℕ) (i : L)
    (hi : Valid p A ρ ν σ (update A X i) b) :
    ν.withDensity (lifted ν p A σ X b m i) =
      (paid p A σ X m i).map (child A X i b) := by
  rw [child_eq hρ hl hA]
  exact move_density (hp i).le (jacobian ν A b X i) _
    (position_meas hρ hl hA b (update A X i))
    (hi.represents.meas m) (hi.represents.at_level m)

end Lift

section Offspring

open RowWalk Address Matrix BranchLaw
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ} {L : Type*} [Fintype L]
    {A : L → InvertibleMatrix I} {ρ : ℝ}
    [MeasurableSpace (Space I)] [BorelSpace (Space I)]
    [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))]
    (μ : Measure (L → Space I)) [μ.IsAddHaarMeasure]
    (ν : Measure (Space (Fin r))) [ν.IsAddHaarMeasure]
    [MeasurableSpace L] [MeasurableSingletonClass L] {p : Measure L} [IsProbabilityMeasure p]
    {σ : ℕ → Frame I r × ℝ → Measure (ℕ → L)}
    (hρ : 0 ≤ ρ) (hl : ρ < 1)
    (hA : ∀ i x, ‖(A i).val.toEuclideanLin x‖ ≤ ρ * ‖x‖)
    (hp : ∀ i, 0 < p.real {i})

variable (hfin : ∀ (m : ℕ) (s : Frame I r × ℝ), IsFiniteMeasure (σ m s))

def meeting (ν : Measure (Space (Fin r))) (p : Measure L) (A : L → InvertibleMatrix I)
    (σ : ℕ → Frame I r × ℝ → Measure (ℕ → L)) (X : Frame I r)
    (m : ℕ) (i j : L) (b : L → Space I) :=
  bill ν ((paid p A σ X m i).map (child A X i b))
    ((paid p A σ X m j).map (child A X j b))

include hfin

omit [Fintype L] [MeasurableSpace (Space I)] [BorelSpace (Space I)]
    [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))]
    [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] [MeasurableSingletonClass L]
    [IsProbabilityMeasure p] in
lemma paid_finite (p : Measure L) (A : L → InvertibleMatrix I) (X : Frame I r)
    (m : ℕ) (i : L) : IsFiniteMeasure (paid p A σ X m i) := by
  unfold paid
  haveI := hfin m (update A X i,0)
  constructor
  rw [Measure.smul_apply,smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

include hρ hl hA hp in
omit [μ.IsAddHaarMeasure] [MeasurableSpace (Space I)] [BorelSpace (Space I)] in
lemma meet_cost (X : Frame I r) (b : L → Space I) (m : ℕ)
    (hv : ∀ i, Valid p A ρ ν σ (update A X i) b) (i j : L) :
    (∫⁻ x, ENNReal.ofReal (short ν p A σ X b m i x) *
      ENNReal.ofReal (short ν p A σ X b m j x) ∂ν) ≤ meeting ν p A σ X m i j b := by
  haveI := paid_finite hfin p A X m
  have hm (k) : Measurable (lifted ν p A σ X b m k) :=
    carried_meas _ _ _ ((hv k).represents.meas m)
  have hn (k x) : ENNReal.ofReal (short ν p A σ X b m k x) ≤ lifted ν p A σ X b m k x :=
    level_bound (hp k) (X.jacobian_pos _) _ _ _ _
  refine (lintegral_mono fun x ↦ mul_le_mul' (hn i x) (hn j x)).trans ?_
  exact product ν _ _ (hm i) (hm j) (paid_law ν hρ hl hA hp X b m i (hv i))
    (paid_law ν hρ hl hA hp X b m j (hv j))

include hρ hl hA

omit [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] [IsProbabilityMeasure p] in
lemma meet_meas (X : Frame I r) (m : ℕ) (i j : L) :
    Measurable (meeting ν p A σ X m i j) := by
  haveI := paid_finite hfin p A X m
  exact bill_meas (child_joint hρ hl hA X i) (child_joint hρ hl hA X j) _ _ ν

omit [IsProbabilityMeasure p] in
lemma meet_average (hh : ρ < 1/2) (X : Frame I r) (m : ℕ) {i j : L} (hne : i ≠ j) (T : ℝ) :
    (∫⁻ b, meeting ν p A σ X m i j b ∂window μ T) ≤
      cost μ ν T ρ * paid p A σ X m i univ * paid p A σ X m j univ := by
  haveI := paid_finite hfin p A X m
  exact distinct hρ hl hA μ ν hh X hne _ _ T

end Offspring

section Assembly

open RowWalk Address Matrix BranchLaw
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ} {L : Type*} [Fintype L]
    {A : L → InvertibleMatrix I} {ρ : ℝ}
    [MeasurableSpace (Space I)] [BorelSpace (Space I)]
    [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))]
    (μ : Measure (L → Space I)) [μ.IsAddHaarMeasure]
    (ν : Measure (Space (Fin r))) [ν.IsAddHaarMeasure]
    [MeasurableSpace L] [MeasurableSingletonClass L] {p : Measure L} [IsProbabilityMeasure p]
    {σ : ℕ → Frame I r × ℝ → Measure (ℕ → L)}
    (hρ : 0 ≤ ρ) (hl : ρ < 1)
    (hA : ∀ i x, ‖(A i).val.toEuclideanLin x‖ ≤ ρ * ‖x‖)
    (hp : ∀ i, 0 < p.real {i})

variable (hfin : ∀ (m : ℕ) (s : Frame I r × ℝ), IsFiniteMeasure (σ m s))
    (H : Profiles p A ρ μ ν (layersAt ν σ A))

def error (ν : Measure (Space (Fin r))) (A : L → InvertibleMatrix I)
    (X : Frame I r) (R : ℝ) (m : ℕ) (s : ℝ) :=
  ∑ i, ENNReal.ofReal (R*X.jacobian (A i)) *
    ENNReal.ofReal (exp (-(m:ℝ)) * ν.real (closedBall 0 s))

include hρ hl hA hp hfin H

omit [μ.IsAddHaarMeasure] [BorelSpace (Space I)] in
set_option maxHeartbeats 550000 in
theorem assemble (X : Frame I r) {R : ℝ} (hr : 0 < R) (m : ℕ) (b : L → Space I)
    (hs : Split ν p A X b (field (layersAt ν σ A) b))
    (hv : ∀ i, Valid p A ρ ν σ (update A X i) b) :
    defect ν p A (layersAt ν σ A) X R b ≤
      ENNReal.ofReal (2*R)⁻¹ * crossSum L (fun i j ↦ meeting ν p A σ X m i j b) +
      error ν A X R m (radius ρ b) := by
  let a := short ν p A σ X b m
  have hm (i) : Measurable (a i) :=
    place_meas _ _ _ (level_meas (hv i).layers m)
  have hn (i x) : 0 ≤ a i x := mul_nonneg (div_pos (hp i) (X.jacobian_pos _)).le
    ENNReal.toReal_nonneg
  have hlo (i) : ∀ᵐ x ∂ν, a i x ≤ pieces p A (layersAt ν σ A) X b i x :=
    below (hp i) (X.jacobian_pos _) (jacobian ν A b X i) (hv i).layers m
  have hlw : ∀ᵐ x ∂ν, ∑ i, a i x ≤ field (layersAt ν σ A) b X x := by
    filter_upwards [hs,ae_all_iff.mpr hlo] with x hx hlx
    rw [hx]
    exact Finset.sum_le_sum fun i _ ↦ hlx i
  unfold defect
  rw [place_sum H hp]
  exact compare_cap hr hm hn hlw _ (fun i j _ ↦
    meet_cost ν hρ hl hA hp hfin X b m hv i j)
    (fun i ↦ ENNReal.ofReal (R*X.jacobian (A i)) *
      ENNReal.ofReal (exp (-(m:ℝ)) * ν.real (closedBall 0 (radius ρ b))))
    (fun i ↦ replace_place (hv i).layers (hp i) (X.jacobian_pos _)
      (jacobian ν A b X i) m R)

end Assembly

end Interaction
end
