import BranchLaw.Profiles
import BranchLaw.Proportion

/-! # Transporting a positive fraction through a word -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace BranchLaw
open FlagRecovery.Barrier Heights Slices Recovery
open scoped BoundedContinuousFunction

section Inclusion

open RowWalk Address Matrix
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}
    {L : Type*} [Fintype L] {A : L → InvertibleMatrix I} {ρ : ℝ}
    (hρ : 0 ≤ ρ)
    (hA : ∀ i x, ‖(A i).val.toEuclideanLin x‖ ≤ ρ * ‖x‖)
    {ω τ : ℕ → L} {n : ℕ} {w : Word L n}
open Metric
variable [MeasurableSpace (Space I)]
    [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))]
    {μ : Measure (L → Space I)}
    {ν : Measure (Space (Fin r))} [ν.IsAddHaarMeasure]
variable [MeasurableSpace L]
variable {p : Measure L}
    (hp : ∀ i, 0 < p.real {i}) (hh : ρ < 1/2) (hc : CriticalModel p A r)
variable {G : Frame I r → (L → Space I) → ℕ → Space (Fin r) → ℝ≥0∞}
    (H : Profiles p A ρ μ ν G)

def site (G : Frame I r → (L → Space I) → ℕ → Space (Fin r) → ℝ≥0∞) (b : L → Space I)
    (X : Frame I r) := {x | 0 < field G b X x}

omit [ν.IsAddHaarMeasure] [MeasurableSpace (Space I)] in
lemma propagates {X : Frame I r} {b : L → Space I} {x : Space (Fin r)}
    (hp : ∀ i, 0 < p.real {i})
    (he : field G b X x = ∑ w : Word L n, term p A b (field G b) X w x)
    (w : Word L n)
    (hh : (through A b X w).symm x ∈ site G b (follow A X w)) :
    x ∈ site G b X := by
  have hw (v : Word L n) : 0 < weight p v := Finset.prod_pos fun _ _ ↦ hp _
  have hn (v : Word L n) : 0 < weight p v / X.jacobian (matrices A v) :=
    div_pos (hw _) (X.jacobian_pos _)
  change 0 < field G b X x
  rw [he]
  apply lt_of_lt_of_le (b := term p A b (field G b) X w x) (mul_pos (hn _) hh)
  exact Finset.single_le_sum (f := fun v : Word L n ↦ term p A b (field G b) X v x)
    (fun v _ ↦ mul_nonneg (hn v).le (field_nn G b (follow A X v) ((through A b X v).symm x)))
    (Finset.mem_univ w)

omit [MeasurableSpace (Space I)] in
lemma inside {X : Frame I r} {b : L → Space I}
    (hp : ∀ i, 0 < p.real {i})
    (he : ∀ᵐ x ∂ν, ∀ n, field G b X x =
      ∑ w : Word L n, term p A b (field G b) X w x)
    (w : Word L n) :
    ∀ᵐ y ∂ν, y ∈ site G b (follow A X w) → through A b X w y ∈ site G b X := by
  filter_upwards [forward_image (volume X w) he] with y hy
  intro hh
  apply propagates hp (hy n) w
  rwa [MeasurableEquiv.symm_apply_apply]

end Inclusion

section Enclosed

open RowWalk Address Matrix
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}
    {L : Type*} [Fintype L] {A : L → InvertibleMatrix I} {ρ : ℝ}
    (hρ : 0 ≤ ρ)
    (hA : ∀ i x, ‖(A i).val.toEuclideanLin x‖ ≤ ρ * ‖x‖)
    {ω τ : ℕ → L} {n : ℕ} {w : Word L n}
open Metric
variable [MeasurableSpace (Space I)]
    [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))]
    {μ : Measure (L → Space I)}
    {ν : Measure (Space (Fin r))} [ν.IsAddHaarMeasure]
variable [MeasurableSpace L]
variable {p : Measure L}
    (hp : ∀ i, 0 < p.real {i}) (hh : ρ < 1/2) (hc : CriticalModel p A r)
variable {G : Frame I r → (L → Space I) → ℕ → Space (Fin r) → ℝ≥0∞}
    (H : Profiles p A ρ μ ν G)

def Enclosed (ν : Measure (Space (Fin r))) (A : L → InvertibleMatrix I)
    (b : L → Space I) (X : Frame I r) (G : Frame I r → (L → Space I) → ℕ → Space (Fin r) → ℝ≥0∞) :=
  ∀ x ∈ range (position A b X),
    ∃ δ : ℝ≥0∞, 0 < δ ∧ ∃ (t : ℕ → ℝ) (k : ℕ → ℕ) (v : ∀ n, Word L (k n)),
      Tendsto t atTop (𝓝[>] 0) ∧ (∀ n, 0 < t n) ∧
      (∀ n, ∀ y ∈ range (position A b (follow A X (v n))),
        dist (through A b X (v n) y) x ≤ t n) ∧
      ∀ n, δ * ENNReal.ofReal (t n ^ r) ≤
        ENNReal.ofReal (X.jacobian (matrices A (v n))) * ν (site G b (follow A X (v n)))

include H hp in
theorem Profiles.cylinders (X : Frame I r) :
    ∀ᵐ b ∂μ, Enclosed ν A b X G →
      ∀ᵐ x ∂ν, x ∈ range (position A b X) ↔ 0 < field G b X x := by
  filter_upwards [H.words X] with b hb
  intro h
  have hm : MeasurableSet (site G b X) := measurableSet_lt measurable_const (H.meas_at X b)
  have hg : ∀ x ∈ range (position A b X), Shares ν (site G b X) x := by
    intro x hx
    obtain ⟨δ,hd,t,k,v,ht,hp',hh,ha⟩ := h x hx
    refine share_from hd ht hp' (fun n ↦ X.jacobian_pos (matrices A (v n)))
      (fun n ↦ through A b X (v n)) (fun n ↦ volume X (v n))
      (fun n ↦ site G b (follow A X (v n))) (fun n ↦ inside hp hb (v n))
      (fun n y hy ↦ hh _ _ (H.support _ b hy)) ?_
    simpa only [Space,finrank_euclideanSpace_fin] using ha
  filter_upwards [density_test hm hg] with x hx
  exact ⟨hx,fun hh ↦ H.support _ _ hh⟩

end Enclosed

end BranchLaw
end
