import Interaction.Correction

/-! # Both sides of the capped integral from any finite layer -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Interaction
open FlagRecovery.Barrier Heights Slices Recovery
open scoped BoundedContinuousFunction
open Metric

section Quarter

open BranchLaw
variable {X : Type*} [MeasurableSpace X] {ν : Measure X}
    {e : X ≃ᵐ X} {p J R : ℝ} {f g : X → ℝ} {G : ℕ → X → ℝ≥0∞}

lemma quarter {x y : ℝ} (hx : x ≤ y) (hr : 0 < R) :
    x ≤ min y R + (4*R)⁻¹ * x^2 := by
  by_cases h : y ≤ R
  · rw [min_eq_left h]
    exact hx.trans (le_add_of_nonneg_right (by positivity))
  rw [min_eq_right (not_le.mp h).le,← sub_le_iff_le_add',le_inv_mul_iff₀ (by positivity : 0 < 4*R)]
  nlinarith only [sq_nonneg (x-2*R)]

lemma quarter_sharp (hr : 0 < R) :
    2*R = min (2*R) R + (4*R)⁻¹ * (2*R)^2 := by
  rw [min_eq_right (by linarith : R ≤ 2*R)]
  field_simp
  ring

variable [MetricSpace X] [SigmaFinite ν] {η : Measure X} {K : Set X}
    (g₀ : Layers ν η K G)

omit [MetricSpace X] in
lemma below_mass (ν : Measure X) (G : ℕ → X → ℝ≥0∞) (m : ℕ) (R : ℝ) :
    cap ν R (level G m) ≤ (ν.withDensity (G m)) univ := by
  rw [← density_mass]
  exact lintegral_mono fun x ↦
    (ENNReal.ofReal_le_ofReal (min_le_left _ _)).trans ENNReal.ofReal_toReal_le

include g₀ in
theorem mass_le (m : ℕ) (hr : 0 < R) :
    (ν.withDensity (G m)) univ ≤ cap ν R (Recovery.profile G) +
      ENNReal.ofReal (4*R)⁻¹ * ∫⁻ x, G m x ^ 2 ∂ν := by
  rw [← density_mass,cap,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_add_left (((profile_meas g₀).min measurable_const).ennreal_ofReal)]
  apply lintegral_mono_ae
  filter_upwards [level_le g₀ m,finite_density g₀] with x hx hf
  have he : G m x ≠ ∞ := ne_top_of_le_ne_top hf (le_iSup (fun j ↦ G j x) m)
  have h := ENNReal.ofReal_le_ofReal (quarter hx hr)
  rw [ENNReal.ofReal_add (le_min (profile_nn _ _) hr.le) (by positivity),
    ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (level_nn _ _ _),
    level,ENNReal.ofReal_toReal he] at h
  exact h

end Quarter

section Bounds

open BranchLaw
open RowWalk Address Matrix
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}
    {L : Type*} [Fintype L] {A : L → InvertibleMatrix I} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hl : ρ < 1)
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
    (hσ : ∀ m : ℕ, Law (levels p A r) Prod.snd d.M d.D (m:ℝ) (σ m))

include hρ hl hA
omit [BorelSpace (Space I)] [MeasurableSpace (Space I)] [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] in
lemma read_mass (X : Frame I r) (b : L → Space I)
    (hv : Valid p A ρ ν σ X b) (m : ℕ) :
    (ν.withDensity (layersAt ν σ A X b m)) univ = σ m (X,0) univ := by
  rw [hv.represents.at_level,BranchLaw.projected,
    Measure.map_apply (position_meas hρ hl hA _ _) MeasurableSet.univ,
    preimage_univ]

omit [BorelSpace (Space I)] [MeasurableSpace (Space I)] [μ.IsAddHaarMeasure] in
lemma read_lower (X : Frame I r) (b : L → Space I) (hv : Valid p A ρ ν σ X b)
    (t : ℝ) (m : ℕ) :
    σ m (X,0) univ ≤ clip ν (layersAt ν σ A) X (exp t) b +
      ENNReal.ofReal (4*exp t)⁻¹ * ∫⁻ x, layersAt ν σ A X b m x ^ 2 ∂ν := by
  rw [← read_mass hρ hl hA ν X b hv]
  exact mass_le hv.layers m (exp_pos _)

include hσ
omit [BorelSpace (Space I)] [MeasurableSpace (Space I)] [μ.IsAddHaarMeasure] in
lemma read_upper (X : Frame I r) (b : L → Space I) (hv : Valid p A ρ ν σ X b)
    (t : ℝ) {m : ℕ} (hm : 0 < m) :
    curve ν (layersAt ν σ A) X t b ≤
      m + reserve d + exp (t-m) * ν.real (closedBall 0 (radius ρ b)) := by
  haveI := (hσ m).finite
  have hu := (replace_layer hv.layers m (exp t)).trans
    (add_le_add (below_mass ν _ _ _) le_rfl)
  rw [read_mass hρ hl hA ν X b hv] at hu
  have hv' := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ENNReal.ofReal_ne_top⟩) hu
  rw [ENNReal.toReal_add (measure_ne_top _ _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top),
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le,
    ENNReal.toReal_ofReal (mul_nonneg (exp_pos _).le measureReal_nonneg),
    ← mul_assoc,← exp_add,← sub_eq_add_neg] at hv'
  refine hv'.trans (add_le_add ?_ le_rfl)
  change (σ m (X,0)).real univ ≤ _
  linarith only [(abs_le.mp (mass_at hσ X hm)).2]

end Bounds

section Unusual

open BranchLaw
open RowWalk Address Matrix
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}
    {L : Type*} [Fintype L] {A : L → InvertibleMatrix I} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hl : ρ < 1)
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
    (hσ : ∀ m : ℕ, Law (levels p A r) Prod.snd d.M d.D (m:ℝ) (σ m))

lemma unit_charge {x y z : ℝ≥0∞} (hx : x ≠ ∞) (hy : y ≠ ∞)
    (ha : x.toReal + 1 ≤ y.toReal) (hb : y ≤ x + z) : 1 ≤ z := by
  apply (ENNReal.add_le_add_iff_left hx).mp
  refine le_trans ?_ hb
  rw [← ENNReal.toReal_le_toReal (ENNReal.add_ne_top.mpr ⟨hx,ENNReal.one_ne_top⟩) hy,
    ENNReal.toReal_add hx ENNReal.one_ne_top,ENNReal.toReal_one]
  exact ha

include hρ hl hA hp hh hσ
theorem unusual (X : Frame I r) {m : ℕ} (hm : 0 < m) (t : ℝ) :
    ∀ᵐ b ∂μ, curve ν (layersAt ν σ A) X t b < (m:ℝ) - reserve d - 1 →
      1 ≤ ENNReal.ofReal (4*exp t)⁻¹ * ∫⁻ x, layersAt ν σ A X b m x ^ 2 ∂ν := by
  have H := verified hρ hA μ ν hp hh hσ
  haveI := (hσ m).finite
  filter_upwards [applicable hρ hA μ ν hp hh hσ X] with b hb
  intro ha
  apply unit_charge (clip_finite H hρ hl hA X (exp t) b) (measure_ne_top _ _)
    _ (read_lower hρ hl hA ν X b hb t m)
  change curve ν (layersAt ν σ A) X t b + 1 ≤ (σ m (X,0)).real univ
  linarith only [ha,(abs_le.mp (mass_at hσ X hm)).1]

variable {Ω : Type*} [MeasurableSpace Ω] {π₀ : Measure Ω}
    {E : Set Ω} {u : Ω → ℝ≥0∞}

omit hρ hl hA hp hh hσ in
lemma rare (he : MeasurableSet E) (ha : ∀ᵐ b ∂π₀, b ∈ E → 1 ≤ u b) :
    π₀ E ≤ ∫⁻ b, u b ∂π₀ := by
  calc
    _ = ∫⁻ b, E.indicator (fun _ ↦ (1:ℝ≥0∞)) b ∂π₀ := by
      rw [lintegral_indicator he,setLIntegral_const,one_mul]
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [ha] with b hb
      by_cases h : b ∈ E
      · rw [indicator_of_mem h]
        exact hb h
      rw [indicator_of_notMem h]
      exact bot_le

end Unusual

section Ceiling

open BranchLaw
open RowWalk Address Matrix
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}
    {L : Type*} [Fintype L] {A : L → InvertibleMatrix I} {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hl : ρ < 1)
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
    (hσ : ∀ m : ℕ, Law (levels p A r) Prod.snd d.M d.D (m:ℝ) (σ m))

def room (L : Type*) [Fintype L] (ν : Measure (Space (Fin r))) (T ρ : ℝ) :=
  ν.real (closedBall 0 (extent L T ρ))

include hρ hl hA
omit [μ.IsAddHaarMeasure] [BorelSpace (Space I)] [MeasurableSingletonClass L]
    [IsProbabilityMeasure p] in
lemma tiny_cap (H : Profiles p A ρ μ ν (layersAt ν σ A))
    (X : Frame I r) (t : ℝ) {T : ℝ} {b : L → Space I} (hb : b ∈ closedBall 0 T) :
    curve ν (layersAt ν σ A) X t b ≤ exp t * room L ν T ρ := by
  have he := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    measure_closedBall_lt_top.ne) (clip_small H hρ hl hA X (exp t) b)
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le] at he
  refine he.trans (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  exact measureReal_mono (closedBall_subset_closedBall (covers hl hb)) measure_closedBall_lt_top.ne

include hσ in
omit [μ.IsAddHaarMeasure] [BorelSpace (Space I)] [MeasurableSpace (Space I)] in
theorem ceiling (X : Frame I r) (t : ℝ) {T : ℝ} {b : L → Space I}
    (hb : b ∈ closedBall 0 T) (hv : Valid p A ρ ν σ X b) :
    curve ν (layersAt ν σ A) X t b ≤ max t 0 + 2 + reserve d + room L ν T ρ := by
  let m := ⌈max t 0⌉₊ + 1
  have hm : 0 < m := Nat.succ_pos _
  have hlo : t ≤ m := by
    unfold m
    push_cast
    linarith only [le_max_left t 0,Nat.le_ceil (max t 0)]
  have hhi : (m:ℝ) ≤ max t 0 + 2 := by
    unfold m
    push_cast
    linarith only [Nat.ceil_lt_add_one (le_max_right t 0)]
  refine (read_upper hρ hl hA ν hσ X b hv t hm).trans
    (add_le_add (add_le_add hhi le_rfl) ?_)
  exact (mul_le_of_le_one_left measureReal_nonneg
    (exp_le_one_iff.mpr (sub_nonpos.mpr hlo))).trans
    (measureReal_mono (closedBall_subset_closedBall (covers hl hb)) measure_closedBall_lt_top.ne)

end Ceiling

end Interaction
end
