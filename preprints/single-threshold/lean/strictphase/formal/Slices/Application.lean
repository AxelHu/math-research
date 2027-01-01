import Slices.Layers

/-! # Critical projections and volume on the projected attractor -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Slices
open FlagRecovery.Barrier Heights

section Attractor

open Address Metric
variable {L E : Type*} [Fintype L] [NormedAddCommGroup E] {ρ : ℝ}

omit [Fintype L] in
lemma partial_cont [TopologicalSpace L] [DiscreteTopology L]
    (f : L → E → E) (hf : ∀ i, Continuous (f i)) (n : ℕ) :
    Continuous (partialPoint f n) := by
  have h : Continuous (Function.uncurry f) := continuous_prod_of_discrete_left.mpr hf
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have ht : Continuous (fun ω : ℕ → L ↦ fun k ↦ ω (k+1)) :=
      continuous_pi fun k ↦ continuous_apply _
    exact h.comp ((continuous_apply 0).prodMk (ih.comp ht))

lemma coded_cont [TopologicalSpace L] [DiscreteTopology L] [CompleteSpace E]
    (f : L → E → E) (hf : ∀ i, Continuous (f i))
    (hρ : 0 ≤ ρ) (hl : ρ < 1) (lip : ∀ i x y, dist (f i x) (f i y) ≤ ρ * dist x y) :
    Continuous (coded f) := by
  have hu : TendstoUniformly (partialPoint f) (coded f) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    intro ε he
    let a := ∑ i, dist 0 (f i 0)
    have hh := ((tendsto_pow_atTop_nhds_zero_of_lt_one hρ hl).const_mul a).div_const (1-ρ)
    rw [mul_zero,zero_div] at hh
    filter_upwards [hh.eventually (gt_mem_nhds he)] with n hn ω
    rw [dist_comm]
    exact (dist_le_of_le_geometric_of_tendsto ρ a hl
      (fun m ↦ series_bound hρ lip m ω) (series_limit hρ hl lip ω) n).trans_lt hn
  exact hu.continuous (Eventually.frequently (Eventually.of_forall (partial_cont f hf)))

section Frame

open RowWalk Matrix
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}
    {A : L → InvertibleMatrix I}
    (hρ : 0 ≤ ρ) (hl : ρ < 1)
    (hA : ∀ i x, ‖(A i).val.toEuclideanLin x‖ ≤ ρ * ‖x‖)
    {ω τ : ℕ → L} {n : ℕ} {w : Word L n}

include hρ hl hA in
lemma range_compact (b : L → Space I) (X : Frame I r) :
    IsCompact (range (position A b X)) := by
  letI : TopologicalSpace L := ⊥
  letI : DiscreteTopology L := ⟨rfl⟩
  have hh := coded_cont (Address.affine (linear A) b)
    (fun i ↦ (linear A i).continuous_of_finiteDimensional.add continuous_const)
    hρ hl (affine_dist b hA)
  exact isCompact_range (X.read.continuous_of_finiteDimensional.comp hh)

end Frame

variable {Ω : Type*} [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E]

lemma vanishes (ν : Measure E) (σ : Measure Ω) {Y : Ω → E}
    (hy : Measurable Y) (hc : IsCompact (range Y)) {x : E} (hx : x ∉ range Y) :
    density ν (σ.map Y) x = 0 := by
  obtain ⟨a,ha,hb⟩ := nhds_basis_closedBall.mem_iff.mp (hc.isClosed.isOpen_compl.mem_nhds hx)
  have he : ∀ᶠ n in atTop, σ.map Y (closedBall x (rad n)) / ν (closedBall 0 (rad n)) = 0 := by
    filter_upwards [tendsto_nhds_of_tendsto_nhdsWithin rad_limit |>.eventually (gt_mem_nhds ha)]
      with n hn
    have hh : Y ⁻¹' closedBall x (rad n) = ∅ := by
      refine eq_empty_of_forall_notMem fun t ht ↦ ?_
      exact hb (closedBall_subset_closedBall hn.le ht) (mem_range_self t)
    rw [Measure.map_apply hy measurableSet_closedBall,hh,measure_empty,ENNReal.zero_div]
  unfold density
  exact Tendsto.liminf_eq (tendsto_const_nhds.congr' (he.mono fun _ h ↦ h.symm))

end Attractor

section Spatial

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

def fields (ν : Measure (Space (Fin r))) (A : L → InvertibleMatrix I)
    (X : Frame I r) (σ : ℕ → Measure (ℕ → L)) (b : L → Space I) (n : ℕ) :=
  density ν (project A X σ b n)

include hρ hl hA hp hh hc

set_option maxHeartbeats 600000 in
theorem spatial :
    ∃ c : ℝ, 0 < c ∧ ∃ σ : Frame I r → ℕ → Measure (ℕ → L), ∀ X : Frame I r,
      (∀ R : ℝ, ∀ m : ℕ,
        Measurable (fun z : (L → Space I) × Space (Fin r) ↦ fields ν A X (σ X) z.1 m z.2) ∧
        (∫⁻ b, ∫⁻ x, fields ν A X (σ X) b m x ^ 2 ∂ν ∂window μ R) ≤
          cost μ ν R ρ * ENNReal.ofReal c * ENNReal.ofReal (exp m)) ∧
      (∀ᵐ b ∂μ, Layers ν ((iid p).map (position A b X)) (closedBall 0 (radius ρ b))
        (fields ν A X (σ X) b)) := by
  obtain ⟨c,hc',σ,hσ⟩ := Heights.simultaneous (ν := ν) hρ hl hA hp hc
  refine ⟨c,hc',σ,fun X ↦ ?_⟩
  obtain ⟨h₁,h₂,h₃⟩ := hσ X
  refine ⟨height_average hρ hl hA μ ν h₁ h₂ hh,?_⟩
  filter_upwards [all_heights hρ hl hA μ ν h₁ h₂ hh] with b hb
  obtain ⟨D,hD,hd⟩ := hb
  exact from_bill ν (h₃ b) hD hd

end Spatial

section Critical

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

include hρ hA hp hh hc

omit [μ.IsAddHaarMeasure] in
lemma original (X : Frame I r) (b : L → Space I) :
    (iid p).map (position A b X) ⟂ₘ ν := by
  have hl : ρ < 1 := by linarith only [hh]
  have hm := measurable_coded hρ hl (affine_dist b hA)
    (fun i ↦ (A i).val.toEuclideanLin.continuous_of_finiteDimensional.add continuous_const)
  have he : (iid p).map (position A b X) =
      ((iid p).map (coded (Address.affine (fun i ↦ (A i).val.toEuclideanLin) b))).map X.read := by
    rw [Measure.map_map X.read.continuous_of_finiteDimensional.measurable hm]
    rfl
  rw [he]
  rcases hc with ⟨hr,hu,hs,hx,h⟩|⟨he,h₁,h₂⟩
  · exact Escape.singular hp hr hu hρ hl hA hs hx h b X
  · exact Escape.full_singular hp he hρ hl hA h₁ h₂ b X

set_option maxHeartbeats 750000 in
theorem critical (X : Frame I r) :
    (∀ b : L → Space I, (iid p).map (position A b X) ⟂ₘ ν) ∧
    ∃ G : (L → Space I) → ℕ → Space (Fin r) → ℝ≥0∞,
      Measurable (fun z : (L → Space I) × Space (Fin r) ↦ totalDensity (G z.1) z.2) ∧
      (∀ b x, x ∉ range (position A b X) → totalDensity (G b) x = 0) ∧
      ∀ᵐ b ∂μ,
        Layers ν ((iid p).map (position A b X)) (closedBall 0 (radius ρ b)) (G b) ∧
        (∀ᵐ x ∂ν, totalDensity (G b) x ≠ ∞) ∧
        (∫⁻ x, totalDensity (G b) x ∂ν) = ∞ ∧ 0 < ν (range (position A b X)) := by
  have hl : ρ < 1 := by linarith only [hh]
  obtain ⟨c,_,σ,H⟩ := spatial hρ hl hA μ ν hp hh hc
  obtain ⟨hm,ha⟩ := H X
  let G := fields ν A X (σ X)
  have supp (b : L → Space I) (x : Space (Fin r)) (hx : x ∉ range (position A b X)) :
      totalDensity (G b) x = 0 :=
    le_antisymm (iSup_le fun n ↦ (vanishes ν (σ X n) (position_meas hρ hl hA b X)
      (range_compact hρ hl hA b X) hx).le) bot_le
  refine ⟨original hρ hA ν hp hh hc X,G,Measurable.iSup (fun n ↦ (hm 0 n).1),supp,?_⟩
  filter_upwards [ha] with b hb
  refine ⟨hb,finite_density hb,infinite hb,(nonzero hb).trans_le (measure_mono ?_)⟩
  intro x hx
  exact not_not.mp fun hn ↦ hx (supp b x hn)

end Critical

end Slices
end
