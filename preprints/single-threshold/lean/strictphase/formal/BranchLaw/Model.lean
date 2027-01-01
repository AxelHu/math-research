import BranchLaw.Balance

/-! # The projected branches of a common lifted system -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace BranchLaw
open FlagRecovery.Barrier Heights Slices Recovery
open scoped BoundedContinuousFunction

section Projected

open RowWalk Address Matrix
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}
    {L : Type*} [Fintype L] {A : L → InvertibleMatrix I} {ρ : ℝ}
    (hρ : 0 ≤ ρ)
    (hA : ∀ i x, ‖(A i).val.toEuclideanLin x‖ ≤ ρ * ‖x‖)
    {ω τ : ℕ → L} {n : ℕ} {w : Word L n}
open Metric
variable [MeasurableSpace (Space I)] [BorelSpace (Space I)]
    [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))]
    (μ : Measure (L → Space I)) [μ.IsAddHaarMeasure]
    (ν : Measure (Space (Fin r))) [ν.IsAddHaarMeasure]
variable [MeasurableSpace L] [MeasurableSingletonClass L]
variable {p : Measure L} [IsProbabilityMeasure p]
    (hp : ∀ i, 0 < p.real {i}) (hh : ρ < 1/2) (hc : CriticalModel p A r)

def branch (A : L → InvertibleMatrix I) (b : L → Space I)
    (X : Frame I r) (i : L) : Space (Fin r) ≃ᵐ Space (Fin r) :=
  BranchLaw.affine (contraction A X i)
    (by rw [contraction_det]; exact X.jacobian_pos _) (X.read (b i))

omit [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    [MeasurableSpace (Space I)] [BorelSpace (Space I)]
    [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] in
lemma on_branch (A : L → InvertibleMatrix I) (b : L → Space I)
    (X : Frame I r) (i : L) (x : Space (Fin r)) :
    branch A b X i x = localMap A b (X,0) i x := rfl

omit [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    [MeasurableSpace (Space I)] [BorelSpace (Space I)] in
lemma jacobian (A : L → InvertibleMatrix I) (b : L → Space I)
    (X : Frame I r) (i : L) :
    ν.map (branch A b X i) = ENNReal.ofReal (X.jacobian (A i))⁻¹ • ν := by
  conv_rhs => rw [← contraction_det A X i]
  exact BranchLaw.transport ν _ _ _

variable {d : Clock (levels p A r) Prod.snd}
    {σ : ℕ → Frame I r × ℝ → Measure (ℕ → L)}
    (R : ∀ m : ℕ, Law (levels p A r) Prod.snd d.M d.D (m:ℝ) (σ m))

def projected (σ : ℕ → Frame I r × ℝ → Measure (ℕ → L))
    (A : L → InvertibleMatrix I) (b : L → Space I)
    (n : ℕ) (s : Frame I r × ℝ) :=
  (σ n s).map (position A b s.1)

include R hρ hA hh in
lemma images (b : L → Space I) :
    Tower d (fun X i ↦ branch A b X i) (closedBall 0 (radius ρ b))
      (projected σ A b) := by
  have hl : ρ < 1 := by linarith
  have hT := projected_trap hρ hl hA b r
  let Y := fun (s : Frame I r × ℝ) ↦ position A b s.1
  have hm (s : Frame I r × ℝ) : Measurable (Y s) := position_meas hρ hl hA _ _
  have ht (s : Frame I r × ℝ) (ω : ℕ → L) :
      Y s ω ∈ closedBall 0 (radius ρ b) := position_bound hρ hl hA b _ _
  exact fun n ↦ image (A := localMap A b) (R n) hm (fun s i ↦ (hT.cont s i).measurable)
    hT.compact.measurableSet ht (position_step hρ hl hA b)

end Projected

section Model

open RowWalk Address Matrix
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}
    {L : Type*} [Fintype L] {A : L → InvertibleMatrix I} {ρ : ℝ}
    (hρ : 0 ≤ ρ)
    (hA : ∀ i x, ‖(A i).val.toEuclideanLin x‖ ≤ ρ * ‖x‖)
    {ω τ : ℕ → L} {n : ℕ} {w : Word L n}
open Metric
variable [MeasurableSpace (Space I)] [BorelSpace (Space I)]
    [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))]
    (μ : Measure (L → Space I)) [μ.IsAddHaarMeasure]
    (ν : Measure (Space (Fin r))) [ν.IsAddHaarMeasure]
variable [MeasurableSpace L] [MeasurableSingletonClass L]
variable {p : Measure L} [IsProbabilityMeasure p]
    (hp : ∀ i, 0 < p.real {i}) (hh : ρ < 1/2) (hc : CriticalModel p A r)
variable {d : Clock (levels p A r) Prod.snd}
    {σ : ℕ → Frame I r × ℝ → Measure (ℕ → L)}
    (R : ∀ m : ℕ, Law (levels p A r) Prod.snd d.M d.D (m:ℝ) (σ m))

def layersAt (ν : Measure (Space (Fin r))) (σ : ℕ → Frame I r × ℝ → Measure (ℕ → L))
    (A : L → InvertibleMatrix I) (X : Frame I r) (b : L → Space I) :=
  fields ν A X (fun n ↦ σ n (X,0)) b

structure Valid (p : Measure L) [IsProbabilityMeasure p] (A : L → InvertibleMatrix I)
    (ρ : ℝ) (ν : Measure (Space (Fin r))) (σ : ℕ → Frame I r × ℝ → Measure (ℕ → L))
    (X : Frame I r) (b : L → Space I) : Prop where
  represents : Represents ν (fun n ↦ projected σ A b n (X,0)) (layersAt ν σ A X b)
  layers : Layers ν ((iid p).map (position A b X)) (closedBall 0 (radius ρ b))
    (layersAt ν σ A X b)

include R hp

omit [MeasurableSpace (Space I)] [BorelSpace (Space I)]
    [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))] in
theorem funded (X : Frame I r) :
    Budget (fun {n} (w : Word L n) ↦ X.jacobian (matrices A w))
        (fun n ↦ σ n (X,0)) (limitCost d) ∧
      (∀ n, NoAtoms (σ n (X,0))) := by
  haveI : Nonempty L := nonempty_of_isProbabilityMeasure p
  haveI : Nontrivial L := multiple d (X,0)
  obtain ⟨q,hq,hq',hb⟩ := atom_gap hp
  exact ⟨budget d R (s := (X,0)) rfl _ (fun w ↦ realized hp A w X 0),
    fun n ↦ diffuse d.walk (R n) hq hq' (fun _ ↦ hb) (X,0)⟩

include hρ hA hh

theorem applicable (X : Frame I r) :
    ∀ᵐ b ∂μ, Valid p A ρ ν σ X b := by
  have hl : ρ < 1 := by linarith
  obtain ⟨ht,hf⟩ := funded hp R X
  filter_upwards [all_heights hρ hl hA μ ν ht hf hh] with b hb
  obtain ⟨D,hD,hb'⟩ := hb
  have hg := BranchLaw.profile ν (Heights.transport hρ hl hA hp d R b X) hD hb'
  exact ⟨hg.1,hg.2⟩

theorem moments (X : Frame I r) (t : ℝ) (n : ℕ) :
    Measurable (fun z : (L → Space I) × Space (Fin r) ↦ layersAt ν σ A X z.1 n z.2) ∧
    (∫⁻ b, ∫⁻ x, layersAt ν σ A X b n x ^ 2 ∂ν ∂window μ t) ≤
      cost μ ν t ρ * ENNReal.ofReal (limitCost d) * ENNReal.ofReal (exp n) := by
  obtain ⟨ht,hf⟩ := funded hp R X
  exact height_average hρ (by linarith) hA μ ν ht hf hh t n

end Model

section Letter

open RowWalk Address Matrix
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}
    {L : Type*} [Fintype L] {A : L → InvertibleMatrix I} {ρ : ℝ}
    (hρ : 0 ≤ ρ)
    (hA : ∀ i x, ‖(A i).val.toEuclideanLin x‖ ≤ ρ * ‖x‖)
    {ω τ : ℕ → L} {n : ℕ} {w : Word L n}
open Metric
variable [MeasurableSpace (Space I)] [BorelSpace (Space I)]
    [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))]
    (μ : Measure (L → Space I)) [μ.IsAddHaarMeasure]
    (ν : Measure (Space (Fin r))) [ν.IsAddHaarMeasure]
variable [MeasurableSpace L] [MeasurableSingletonClass L]
variable {p : Measure L} [IsProbabilityMeasure p]
    (hp : ∀ i, 0 < p.real {i}) (hh : ρ < 1/2) (hc : CriticalModel p A r)
variable {d : Clock (levels p A r) Prod.snd}
    {σ : ℕ → Frame I r × ℝ → Measure (ℕ → L)}
    (R : ∀ m : ℕ, Law (levels p A r) Prod.snd d.M d.D (m:ℝ) (σ m))

def totalAt (ν : Measure (Space (Fin r))) (σ : ℕ → Frame I r × ℝ → Measure (ℕ → L))
    (A : L → InvertibleMatrix I) (X : Frame I r) (b : L → Space I) :=
  Recovery.profile (layersAt ν σ A X b)

def Split (ν : Measure (Space (Fin r))) (p : Measure L)
    (A : L → InvertibleMatrix I) (X : Frame I r)
    (b : L → Space I) (F : Frame I r → Space (Fin r) → ℝ) :=
  ∀ᵐ x ∂ν, F X x = ∑ i, p.real {i} / X.jacobian (A i) *
    F (update A X i) ((branch A b X i).symm x)

include R hρ hA hp hh in
set_option maxHeartbeats 600000 in
theorem splitting (X : Frame I r) (b : L → Space I)
    (hx : Valid p A ρ ν σ X b) (hj : ∀ i, Valid p A ρ ν σ (update A X i) b) :
    Split ν p A X b (fun W ↦ totalAt ν σ A W b) := by
  have hf := images hρ hA hh R b
  have he := balance (A := fun W i ↦ branch A b W i) (G := fun W ↦ layersAt ν σ A W b)
    (T := projected_trap hρ (by linarith) hA b r) hf X (branch A b X)
    (fun i ↦ X.jacobian (A i)) (fun _ ↦ rfl) (jacobian ν A b X) hx.represents
    (fun i ↦ (hj i).represents)
  filter_upwards [he,finite_density hx.layers] with x h hfin
  exact from_ennreal (f := fun i ↦ totalDensity (layersAt ν σ A (update A X i) b))
    (e := branch A b X) (x := x) hp (fun i ↦ X.jacobian_pos (A i)) hfin h

end Letter

end BranchLaw
end
