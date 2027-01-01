import LatticeRead.Space

/-! # The matrix model supplies the common event -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace LatticeRead

section Parameters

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
    (μ : Measure (L → Space (Fin r))) [μ.IsAddHaarMeasure]
    (d : Clock (levels p A r) Prod.snd)
open Interaction

def fieldAt (ν : Measure (Space (Fin r))) (σ : ℕ → Unit × ℝ → Measure (ℕ → L))
    (A : L → InvertibleMatrix (Fin r)) (b : L → Space (Fin r)) :=
  totalAt ν (replay σ) A (axes r) b

include hρ hh hA R H

omit [μ.IsAddHaarMeasure] in
theorem make_system (hs : Profiles p A ρ μ ν (layersAt ν (replay σ) A))
    (b : L → Space (Fin r)) (hx : Valid p A ρ ν (replay σ) (axes r) b) :
    Cascade ν (fieldAt ν σ A b) (fun i ↦ p.real {i}) m h (original A b) := by
  have hl : ρ < 1 := by linarith
  refine ⟨H.walk,H.span,?_,?_,fixed_law hρ hh hA R ν H b hx⟩
  · refine supported (hs.meas_at (axes r) b) (field_nn _ _ _)
      (K := closedBall 0 (radius ρ b)) measurableSet_closedBall measure_closedBall_lt_top.ne ?_
    intro y hy
    obtain ⟨ω,rfl⟩ := hs.support (axes r) b hy
    exact position_bound hρ hl hA _ _ _
  intro i
  rw [← determinant H]
  exact inverse_volume (det_abs _) (original_map ν A b i)

include d in
theorem bounded_above {b : L → Space (Fin r)}
    (P : Profile ν (fieldAt ν σ A b)) (hx : Valid p A ρ ν (replay σ) (axes r) b) :
    ∃ a : ℝ, ∀ᶠ n in atTop, sample h (total ν (fieldAt ν σ A b) trim) 0 n ≤ a := by
  let T := dist b 0
  have hb : b ∈ closedBall 0 T := mem_closedBall.mpr le_rfl
  refine ⟨2+reserve d+room L ν T ρ,?_⟩
  filter_upwards [eventually_ge_atTop (0:ℤ)] with n hn
  have ht := Interaction.ceiling hρ (by linarith) hA ν (d := d)
    (inherit_laws R d) (axes r) (n*h) hb hx
  rw [sample,zero_add,P.curve,sub_le_iff_le_add]
  rw [max_eq_left (mul_nonneg (show (0:ℝ) ≤ n by exact_mod_cast hn) H.span.le)] at ht
  exact ht.trans_eq (by ring)

end Parameters

section Typical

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
    (μ : Measure (L → Space (Fin r))) [μ.IsAddHaarMeasure]
    (d : Clock (levels p A r) Prod.snd)
open Interaction

include hρ hh hA R H d

set_option maxHeartbeats 440000 in
lemma window_return (T : ℝ) :
    ∀ᵐ b ∂window μ T, ∃ c : ℝ, ∃ᶠ n in atTop,
      c ≤ sample h (fun t ↦ curve ν (layersAt ν (replay σ) A) (axes r) t b) 0 n := by
  let X := axes r
  let U := |correction p A X|
  have hs := verified hρ hA μ ν H.pos hh (d := d) (inherit_laws R d)
  apply laplace_return
    (C := fun b t ↦ curve ν (layersAt ν (replay σ) A) X t b)
    (d := correction p A X)
    (fun t ↦ (clip_meas hs X (exp t)).ennreal_toReal)
    (laplace_finite (π₀ := window μ T) (by norm_num : (1:ℝ)/2 < 1) (allowance L ν T ρ (reserve d) U)
      (tailCost μ ν T ρ (limitCost d)))
  intro n
  exact centered hρ hA μ ν H.pos hh (d := d) (inherit_laws R d) X T
    (mul_nonneg (Nat.cast_nonneg n) H.span.le) (le_refl _) (by norm_num)

theorem recurring :
    ∀ᵐ b ∂μ, ∃ c : ℝ, ∃ᶠ n in atTop,
      c ≤ sample h (fun t ↦ curve ν (layersAt ν (replay σ) A) (axes r) t b) 0 n := by
  have hr (k : ℕ) := window_return hρ hh hA R ν H μ d (k:ℝ)
  filter_upwards [ae_all_iff.mpr fun k ↦
    (ae_restrict_iff' measurableSet_closedBall).mp (hr k)] with b hb
  obtain ⟨t,ht⟩ := exists_nat_ge (dist b 0)
  exact hb t (mem_closedBall.mpr ht)

end Typical

section MatrixData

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
    (μ : Measure (L → Space (Fin r))) [μ.IsAddHaarMeasure]
    (d : Clock (levels p A r) Prod.snd)
open Interaction

include hρ hh hA H

set_option maxHeartbeats 580000 in
theorem prepare :
    ∃ G : Frame (Fin r) r → (L → Space (Fin r)) → ℕ → Space (Fin r) → ℝ≥0∞,
      Profiles p A ρ μ ν G ∧
      ∀ᵐ b ∂μ, let f := field G b (axes r);
              Cascade ν f (fun i ↦ p.real {i}) m h (original A b) ∧
              Data (fun i ↦ p.real {i}) m h (total ν f trim) (total ν f high) (total ν f keep) := by
  obtain ⟨D⟩ := clock H
  obtain ⟨d⟩ := clock_of_model H.pos H.critical (axes r)
  haveI : Nonempty L := nonempty_of_isProbabilityMeasure p
  choose σ R using fun n : ℕ ↦ addresses D.walk (n:ℝ)
  have hs := verified hρ hA μ ν H.pos hh (d := d) (inherit_laws R d)
  refine ⟨layersAt ν (replay σ) A,hs,?_⟩
  filter_upwards [applicable hρ hA μ ν H.pos hh (d := d) (inherit_laws R d) (axes r),
    recurring hρ hh hA R ν H μ d] with b hb hr
  have he := make_system hρ hh hA R ν H μ hs b hb
  obtain ⟨a,ha⟩ := bounded_above hρ hh hA R ν H d he.profile hb
  obtain ⟨c,hc⟩ := hr
  have hv : total ν (fieldAt ν σ A b) trim =
      fun t ↦ curve ν (layersAt ν (replay σ) A) (axes r) t b :=
    funext fun t ↦ he.profile.curve t
  rw [← hv] at hc
  exact ⟨he,he.data ha hc⟩

end MatrixData

section ScalarMain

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
variable (ν : Measure (Space (Fin r))) [ν.IsAddHaarMeasure]
    (H : Arithmetic p A m h) (μ : Measure (L → Space (Fin r))) [μ.IsAddHaarMeasure]

def superlevel {X : Type*} [MeasurableSpace X] (ν : Measure X) (G : X → ℝ) (t : ℝ) :=
  exp t * ν.real {y | exp t < G y}

include hρ hh hA H in
theorem scalar_recovery :
    ∃ G : (L → Space (Fin r)) → Space (Fin r) → ℝ,
      Measurable (Function.uncurry G) ∧ (∀ b y, 0 ≤ G b y) ∧
      ∀ᵐ b ∂μ, Returns ν ((iid p).map (position A b (axes r))) (G b) ∧
        ∃ c k, Strict h (total ν (G b) trim) (superlevel ν (G b)) c k := by
  obtain ⟨U,P,he⟩ := prepare hρ hh hA ν H μ
  refine ⟨fun b ↦ field U b (axes r),P.meas _,fun b ↦ field_nn _ _ _,?_⟩
  filter_upwards [he,P.positive (axes r)] with b hb hr
  obtain ⟨D,M⟩ := hb
  let C := total ν (field U b (axes r)) trim
  let B := total ν (field U b (axes r)) keep
  refine ⟨hr.2,fun x ↦ limitAt h C x-x,coefficient h C B,?_⟩
  rw [show superlevel ν (field U b (axes r)) = total ν (field U b (axes r)) high
    from (funext D.profile.strict_mass).symm]
  exact M.outcome

end ScalarMain

end LatticeRead
end
