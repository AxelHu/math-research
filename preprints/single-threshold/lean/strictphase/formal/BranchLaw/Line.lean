import BranchLaw.Cylinders
import BranchLaw.Lengths

/-! # Positive densities in one dimension and a recurrence criterion -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace BranchLaw
open FlagRecovery.Barrier Heights Slices Recovery
open scoped BoundedContinuousFunction

section Axes

open RowWalk Matrix
variable {I : Type*} [Fintype I]

lemma orientations (he : Fintype.card I = 1) : Finite (Frame I 1) := by
  obtain ⟨h⟩ := Fintype.card_eq_one_iff_nonempty_unique.mp he
  letI : Unique I := h
  have unit (X : Frame I 1) :
      X.mat default 0 = 1 ∨ X.mat default 0 = -1 := by
    have hm := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) X.orth
    apply sq_eq_one_iff.mp
    simpa only [Matrix.mul_apply,Fintype.sum_unique,transpose_apply,one_apply_eq,pow_two] using hm
  apply Finite.of_injective (fun X : Frame I 1 ↦ X.mat default 0 = 1)
  intro X Y hxy
  have hi := Iff.of_eq hxy
  have ht : X.mat default 0 = Y.mat default 0 := by
    by_cases hx : X.mat default 0 = 1
    · exact hx.trans (hi.mp hx).symm
    exact ((unit X).resolve_left hx).trans ((unit Y).resolve_left (mt hi.mpr hx)).symm
  change (⟨X.mat,X.orth⟩ : Frame I 1) = ⟨Y.mat,Y.orth⟩
  apply Subtype.ext
  change X.mat = Y.mat
  ext i j
  rwa [Subsingleton.elim i default,Subsingleton.elim j 0]

end Axes

section LineBalls

open RowWalk Address Matrix
variable {I : Type*} [Fintype I] [LinearOrder I]
    {L : Type*} [Fintype L] {A : L → InvertibleMatrix I} {ρ : ℝ}
    (hρ : 0 ≤ ρ)
    (hA : ∀ i x, ‖(A i).val.toEuclideanLin x‖ ≤ ρ * ‖x‖)
    {ω τ : ℕ → L} {n : ℕ} {w : Word L n}
open Metric
variable [MeasurableSpace (Space I)]
    [MeasurableSpace (Space (Fin 1))] [BorelSpace (Space (Fin 1))]
    {μ : Measure (L → Space I)}
    {ν : Measure (Space (Fin 1))} [ν.IsAddHaarMeasure]
variable [MeasurableSpace L]
variable {p : Measure L}
    (hp : ∀ i, 0 < p.real {i}) (hh : ρ < 1/2)
variable {G : Frame I 1 → (L → Space I) → ℕ → Space (Fin 1) → ℝ≥0∞}
    (H : Profiles p A ρ μ ν G)

def Recurrent (ν : Measure (Space (Fin 1))) (A : L → InvertibleMatrix I)
    (b : L → Space I) (X : Frame I 1) (G : Frame I 1 → (L → Space I) → ℕ → Space (Fin 1) → ℝ≥0∞) :=
  ∀ ω : ℕ → L, ∃ c : ℝ≥0∞, 0 < c ∧ ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
    ∀ n, c ≤ ν (site G b (follow A X (Escape.initial (k n) ω)))

include hρ hh hA in
omit [MeasurableSpace (Space I)] [MeasurableSpace L] [ν.IsAddHaarMeasure] in
lemma covered {b : L → Space I} {X : Frame I 1} (h : Recurrent ν A b X G) :
    Enclosed ν A b X G := by
  have hl : ρ < 1 := by linarith
  rintro _ ⟨ω,rfl⟩
  obtain ⟨c,hc,k,hk,hq⟩ := h ω
  let v := fun n ↦ Escape.initial (k n) ω
  let j := fun n ↦ X.jacobian (matrices A (v n))
  have hj (n) : 0 < j n := X.jacobian_pos _
  have ht : Tendsto j atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ (hj n).le) (fun n ↦ word_le hA X (v n))
      ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ hl).comp hk)
  have hw := width_pos hl b
  have hw' := (ENNReal.ofReal_pos.mpr hw).ne'
  let t := fun n ↦ j n * width ρ b
  have ht' : ∀ n, 0 < t n := fun n ↦ mul_pos (hj n) hw
  refine ⟨c / ENNReal.ofReal (width ρ b),ENNReal.div_pos hc.ne' ENNReal.ofReal_ne_top,
    t,k,v,tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall ht'⟩,ht',?_,?_⟩
  · simpa only [zero_mul] using ht.mul_const (width ρ b)
  · exact fun n y hy ↦ thin_image hρ hl hA X (ω := ω) (w := v n) rfl y hy
  intro n
  unfold t
  rw [pow_one,ENNReal.ofReal_mul (hj n).le,mul_left_comm,
    ENNReal.div_mul_cancel hw' ENNReal.ofReal_ne_top]
  exact mul_le_mul_right (hq n) _

end LineBalls

section Line

open RowWalk Address Matrix
variable {I : Type*} [Fintype I] [LinearOrder I]
    {L : Type*} [Fintype L] {A : L → InvertibleMatrix I} {ρ : ℝ}
    (hρ : 0 ≤ ρ)
    (hA : ∀ i x, ‖(A i).val.toEuclideanLin x‖ ≤ ρ * ‖x‖)
    {ω τ : ℕ → L} {n : ℕ} {w : Word L n}
open Metric
variable [MeasurableSpace (Space I)]
    [MeasurableSpace (Space (Fin 1))] [BorelSpace (Space (Fin 1))]
    {μ : Measure (L → Space I)}
    {ν : Measure (Space (Fin 1))} [ν.IsAddHaarMeasure]
variable [MeasurableSpace L]
variable {p : Measure L}
    (hp : ∀ i, 0 < p.real {i}) (hh : ρ < 1/2)
variable {G : Frame I 1 → (L → Space I) → ℕ → Space (Fin 1) → ℝ≥0∞}
    (H : Profiles p A ρ μ ν G)

def Visits (A : L → InvertibleMatrix I) (X : Frame I 1) (D : Finset (Frame I 1)) :=
  ∀ ω : ℕ → L, ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
    ∀ n, follow A X (Escape.initial (k n) ω) ∈ D

include H in
theorem Profiles.recurrent {D : Finset (Frame I 1)} {X : Frame I 1}
    (hv : Visits A X D) :
    ∀ᵐ b ∂μ, Recurrent ν A b X G := by
  have hh (s : D) : ∀ᵐ b ∂μ, 0 < ν (site G b s.val) :=
    (H.positive _).mono fun _ h ↦ h.1
  filter_upwards [ae_all_iff.mpr hh] with b hb
  intro ω
  obtain ⟨k,hk,hf⟩ := hv ω
  obtain ⟨Y,hy,hmin⟩ := D.exists_min_image (fun Y ↦ ν (site G b Y)) ⟨_,hf 0⟩
  exact ⟨_,hb ⟨Y,hy⟩,k,hk,fun n ↦ hmin _ (hf n)⟩

include H hρ hA hp hh

theorem Profiles.returns_to (X : Frame I 1) (D : Finset (Frame I 1))
    (hv : Visits A X D) :
    ∀ᵐ b ∂μ, ∀ᵐ x ∂ν, x ∈ range (position A b X) ↔ 0 < field G b X x := by
  filter_upwards [H.cylinders hp X,H.recurrent hv] with b h₁ h₂
  exact h₁ (covered hρ hA hh h₂)

theorem Profiles.line (X : Frame I 1) (he : Fintype.card I = 1) :
    ∀ᵐ b ∂μ, ∀ᵐ x ∂ν, x ∈ range (position A b X) ↔ 0 < field G b X x := by
  haveI := orientations he
  letI := Fintype.ofFinite (Frame I 1)
  apply H.returns_to hρ hA hp hh X Finset.univ
  exact fun _ ↦ ⟨id,tendsto_id,fun _ ↦ Finset.mem_univ _⟩

end Line

end BranchLaw
end
