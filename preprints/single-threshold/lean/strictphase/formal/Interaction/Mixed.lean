import BranchLaw.Application

/-! # Mixed pair counts and two distinct first letters -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Interaction
open FlagRecovery.Barrier Heights Slices Recovery
open scoped BoundedContinuousFunction
open Metric

section Cross

variable {T Ω Z F : Type*} [MeasurableSpace T] [MeasurableSpace Ω] [MeasurableSpace Z]
    [MetricSpace F] [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
    {Y : T → Ω → F} {V : T → Z → F}
    (hY : Measurable (Function.uncurry Y)) (hV : Measurable (Function.uncurry V))
    (σ : Measure Ω) (τ : Measure Z) [IsFiniteMeasure σ] [IsFiniteMeasure τ]

def meets (Y : T → Ω → F) (V : T → Z → F) (ε : ℝ) :=
  {z : T × (Ω × Z) | dist (Y z.1 z.2.1) (V z.1 z.2.2) ≤ ε}

def pairs (B C : Measure F) (ε : ℝ) :=
  (B.prod C) {x | dist x.1 x.2 ≤ ε}

lemma balls (B C : Measure F) [IsFiniteMeasure B] [IsFiniteMeasure C] (ε : ℝ) :
    pairs B C ε = ∫⁻ x, C (closedBall x ε) ∂B := by
  have ht : MeasurableSet {x : F × F | dist x.1 x.2 ≤ ε} :=
    measurableSet_le (measurable_fst.dist measurable_snd) measurable_const
  rw [pairs,Measure.prod_apply ht]
  apply lintegral_congr
  intro x
  congr 1
  ext y
  simp [Metric.mem_closedBall,dist_comm]

include hY hV

lemma meets_meas (ε : ℝ) : MeasurableSet (meets Y V ε) :=
  measurableSet_le ((hY.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).dist
    (hV.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))) measurable_const

lemma pairs_map (p : T) (ε : ℝ) :
    pairs (σ.map (Y p)) (τ.map (V p)) ε = (σ.prod τ) (Prod.mk p ⁻¹' meets Y V ε) := by
  have ht : MeasurableSet {x : F × F | dist x.1 x.2 ≤ ε} :=
    measurableSet_le (measurable_fst.dist measurable_snd) measurable_const
  have hm : Measurable (Y p) := hY.comp measurable_prodMk_left
  have hn : Measurable (V p) := hV.comp measurable_prodMk_left
  rw [pairs,Measure.map_prod_map σ τ hm hn,Measure.map_apply (hm.prodMap hn) ht]
  rfl

lemma pair_meas (ε : ℝ) :
    Measurable (fun p ↦ pairs (σ.map (Y p)) (τ.map (V p)) ε) := by
  simp only [pairs_map hY hV]
  exact measurable_measure_prodMk_left (meets_meas hY hV ε)

lemma exchange (π₀ : Measure T) [SFinite π₀] (ε : ℝ) :
    (∫⁻ p, pairs (σ.map (Y p)) (τ.map (V p)) ε ∂π₀) =
      ∫⁻ z, π₀ {p | dist (Y p z.1) (V p z.2) ≤ ε} ∂σ.prod τ := by
  simp only [pairs_map hY hV]
  rw [← Measure.prod_apply (meets_meas hY hV ε),Measure.prod_apply_symm (meets_meas hY hV ε)]
  rfl

end Cross

section Averages

variable {T Ω Z F : Type*} [MeasurableSpace T] [MeasurableSpace Ω] [MeasurableSpace Z]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    {Y : T → Ω → F} {V : T → Z → F}
    (hY : Measurable (Function.uncurry Y)) (hV : Measurable (Function.uncurry V))
    (σ : Measure Ω) (τ : Measure Z) [IsFiniteMeasure σ] [IsFiniteMeasure τ]
    (π₀ : Measure T) [SFinite π₀] (ν : Measure F) [ν.IsAddHaarMeasure]

def count (ν B C : Measure F) (n : ℕ) := pairs B C (rad n) / ν (closedBall 0 (rad n))

def bill (ν B C : Measure F) := liminf (count ν B C) atTop

include hY hV

omit [ν.IsAddHaarMeasure] in
lemma count_meas (n : ℕ) :
    Measurable (fun b ↦ count ν (σ.map (Y b)) (τ.map (V b)) n) :=
  (pair_meas hY hV σ τ _).div_const _

omit [ν.IsAddHaarMeasure] in
lemma bill_meas : Measurable (fun b ↦ bill ν (σ.map (Y b)) (τ.map (V b))) :=
  Measurable.liminf (count_meas hY hV σ τ ν)

theorem mixed {C : ℝ≥0∞}
    (ht : ∀ ω τ ε, π₀ {t | dist (Y t ω) (V t τ) ≤ ε} ≤ ν (closedBall 0 ε)*C) :
    (∫⁻ b, bill ν (σ.map (Y b)) (τ.map (V b)) ∂π₀) ≤
      C * σ univ * τ univ := by
  refine (lintegral_liminf_le (count_meas hY hV σ τ ν)).trans ?_
  refine liminf_le_of_frequently_le ?_
  apply Eventually.frequently
  filter_upwards with n
  have hb : (∫⁻ b, pairs (σ.map (Y b)) (τ.map (V b)) (rad n) ∂π₀) ≤
      (ν (closedBall 0 (rad n))*C) * (σ univ * τ univ) := by
    rw [exchange hY hV]
    refine (lintegral_mono (μ := σ.prod τ) (fun a ↦ ht a.1 a.2 (rad n))).trans_eq ?_
    simp [Measure.prod_apply]
    ac_rfl
  simp only [count,div_eq_mul_inv,lintegral_mul_const _ (pair_meas hY hV σ τ _)]
  refine (mul_le_mul_left hb _).trans_eq ?_
  rw [mul_assoc (ν _),mul_right_comm (ν _) _ (ν _)⁻¹,
    ENNReal.mul_inv_cancel (size_pos ν n) measure_closedBall_lt_top.ne,one_mul]
  ac_rfl

end Averages

section Product

open Metric
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (ν : Measure F) [ν.IsAddHaarMeasure] (B C : Measure F)
    [IsFiniteMeasure B] [IsFiniteMeasure C]

omit [ν.IsAddHaarMeasure] in
theorem diagonal : (∫⁻ x, density ν C x ∂B) ≤ bill ν B C := by
  let f := fun n x ↦ C (closedBall x (rad n)) / ν (closedBall 0 (rad n))
  have hm (n) : Measurable (f n) := (size_meas C n).div_const _
  have he (n) : (∫⁻ x, f n x ∂B) = count ν B C n := by
    simp only [count,f,div_eq_mul_inv,lintegral_mul_const _ (size_meas C n),balls]
  have hh := lintegral_liminf_le (μ := B) hm
  simp only [he] at hh
  exact hh

theorem product {f g : F → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g)
    (hb : ν.withDensity f = B) (hc : ν.withDensity g = C) :
    (∫⁻ x, f x * g x ∂ν) ≤ bill ν B C := by
  have ha : C ≪ ν := by
    rw [← hc]
    exact withDensity_absolutelyContinuous ν _
  have hv := (withDensity_eq_iff_of_sigmaFinite hg.aemeasurable
    (density_meas ν C).aemeasurable).mp (hc.trans (Slices.law ν C ha).symm)
  have hw : ∀ᵐ x ∂ν, f x * g x = f x * density ν C x :=
    hv.mono fun _ h ↦ congrArg (_ * ·) h
  rw [lintegral_congr_ae hw]
  have hh := lintegral_withDensity_eq_lintegral_mul ν hf (density_meas ν C)
  rw [hb] at hh
  exact hh.symm.le.trans (diagonal ν B C)

end Product

section Children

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

def child (A : L → InvertibleMatrix I) (X : Frame I r) (i : L)
    (b : L → Space I) (ω : ℕ → L) :=
  position A b X (Address.prepend i ω)

include hρ hl hA

omit [ν.IsAddHaarMeasure] [μ.IsAddHaarMeasure] in
set_option maxHeartbeats 550000 in
lemma child_joint (X : Frame I r) (i : L) :
    Measurable (Function.uncurry (child A X i)) := by
  have hm : Measurable (Address.prepend i) := by
    apply measurable_pi_lambda
    intro n
    cases n with
    | zero => exact measurable_const
    | succ j => exact measurable_pi_apply j
  let g := fun z : (L → Space I) × (ℕ → L) ↦ (z.1, Address.prepend i z.2)
  have hg : Measurable g := measurable_fst.prodMk (hm.comp measurable_snd)
  change Measurable (Function.uncurry (fun b ↦ position A b X) ∘ g)
  exact (joint hρ hl hA X).comp hg

omit [MeasurableSpace L] [MeasurableSingletonClass L]
    [MeasurableSpace (Space I)] [BorelSpace (Space I)]
    [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure] in
lemma child_eq (X : Frame I r) (i : L) (b : L → Space I) :
    child A X i b = (branch A b X i) ∘ position A b (update A X i) := by
  funext ω
  exact position_step hρ hl hA b (X,0) i ω

theorem distinct (hh : ρ < 1/2) (X : Frame I r) {i j : L} (hne : i ≠ j)
    (σ τ : Measure (ℕ → L)) [IsFiniteMeasure σ] [IsFiniteMeasure τ] (T : ℝ) :
    (∫⁻ b, bill ν (σ.map (child A X i b)) (τ.map (child A X j b)) ∂window μ T) ≤
      cost μ ν T ρ * σ univ * τ univ := by
  apply mixed (child_joint hρ hl hA X i) (child_joint hρ hl hA X j)
  intro ω τ ε
  let w : Word L 0 := Fin.elim0
  have hbox (v : ℕ → L) : v ∈ box w := Subsingleton.elim (Escape.initial 0 v) w
  have ht := tube hρ hl hA μ ν hh (hbox (Address.prepend i ω))
    (hbox (Address.prepend j τ)) hne X T ε
  rw [matrices,X.jacobian_eq,RowWalk.pull_one,LinearMap.id_apply,X.unit,
    inv_one,ENNReal.ofReal_one,mul_one] at ht
  exact ht

end Children

end Interaction
end
