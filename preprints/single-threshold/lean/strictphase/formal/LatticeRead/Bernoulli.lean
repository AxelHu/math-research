import LatticeRead.Weak

/-! # The actual Bernoulli image and the strict level limit -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace LatticeRead

section Law

variable {X : Type*} [MeasurableSpace X] {ν : Measure X} {G : X → ℝ}
variable {L : Type*} [Fintype L] {p : L → ℝ} {m : L → ℤ} {h : ℝ}
    {e : L → X ≃ᵐ X} {F : ℝ → ℝ → ℝ}
variable [MetricSpace X] {η : Measure X} {f : X → ℝ} {R : ℝ} {z : X}
variable [IsProbabilityMeasure η]

omit [MetricSpace X] in
lemma decompose_measure (hp : ∀ i, 0 < p i)
    (ha : ∀ S, MeasurableSet S → η.real S = ∑ i, p i * η.real (e i ⁻¹' S)) :
    η = Measure.sum (fun i ↦ ENNReal.ofReal (p i) • η.map (e i)) := by
  ext S hS
  have he := congrArg ENNReal.ofReal (ha S hS)
  rw [ofReal_measureReal (measure_ne_top _ _),ENNReal.ofReal_sum_of_nonneg
    (fun i _ ↦ mul_nonneg (hp i).le measureReal_nonneg)] at he
  rw [Measure.sum_apply _ hS,tsum_fintype,he]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Measure.smul_apply,smul_eq_mul,MeasurableEquiv.map_apply,ENNReal.ofReal_mul (hp _).le,
    ofReal_measureReal (measure_ne_top _ _)]

lemma base_eq (hp : ∀ i, 0 < p i)
    (ha : ∀ S, MeasurableSet S → η.real S = ∑ i, p i * η.real (e i ⁻¹' S))
    (f : X → ℝ) (hf : Test f) :
    base η f = ∑ i, p i * base η (f ∘ e i) := by
  have he := decompose_measure hp ha
  have hi := hf.finite η
  rw [he] at hi
  rw [base]
  conv_lhs => rw [he,integral_sum_measure hi,tsum_fintype]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_measure,ENNReal.toReal_ofReal (hp _).le,smul_eq_mul,integral_map_equiv]
  rfl

end Law

section Picture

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

def imageLaw (p : Measure L) (A : L → InvertibleMatrix (Fin r)) (b : L → Space (Fin r)) :=
  (iid p).map (position A b (axes r))

omit [Fintype L] [MeasurableSingletonClass L] [BorelSpace (Space (Fin r))] in
lemma image_eq (p : Measure L) (A : L → InvertibleMatrix (Fin r)) (b : L → Space (Fin r)) :
    imageLaw p A b = (iid p).map
      (Address.coded (Address.affine (fun i ↦ (A i).val.toEuclideanLin) b)) := by
  rw [imageLaw]
  congr 1
  ext1
  exact plain _

include hρ hh hA

lemma probability (b : L → Space (Fin r)) : IsProbabilityMeasure (imageLaw p A b) := by
  rw [image_eq]
  exact (series_stationary p b hρ (by linarith) hA).1

include H in
omit [ν.IsAddHaarMeasure] [μ.IsAddHaarMeasure] in
theorem picture {U : Frame (Fin r) r → (L → Space (Fin r)) → ℕ → Space (Fin r) → ℝ≥0∞}
    (P : Profiles p A ρ μ ν U) (b : L → Space (Fin r)) :
    Geometry (imageLaw p A b) (field U b (axes r)) (fun i ↦ p.real {i})
      (original A b) 0 (radius ρ b) := by
  have hl : ρ < 1 := by linarith
  haveI : IsProbabilityMeasure (imageLaw p A b) := probability hρ hh hA b
  refine ⟨radius_nn hl _,base_eq H.pos ?_,?_,?_,?_,?_⟩
  · rw [image_eq]
    exact (series_stationary p b hρ hl hA).2
  · apply (ae_map_iff (position_meas hρ hl hA b (axes r)).aemeasurable
      (measurableSet_le (measurable_id.dist measurable_const) measurable_const)).mpr
    exact Eventually.of_forall (position_bound hρ hl hA b _)
  · intro y hy
    obtain ⟨ω,rfl⟩ := P.support (axes r) b hy
    exact position_bound hρ hl hA _ _ _
  · intro i x hx
    rw [original_apply,dist_zero_right]
    rw [dist_zero_right] at hx
    exact (norm_add_le _ _).trans ((add_le_add (hA i x) le_rfl).trans (enclosed hρ hl b i hx))
  intro i x y
  have he : dist (original A b i x) (original A b i y) ≤ ρ * dist x y := affine_dist b hA i x y
  linarith only [he,mul_le_mul_of_nonneg_right hh.le (dist_nonneg (x := x) (y := y))]

end Picture

section EveryPhase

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

include hρ hh hA H in
set_option maxHeartbeats 520000 in
theorem every_phase :
    ∃ G : (L → Space (Fin r)) → Space (Fin r) → ℝ,
      Measurable (Function.uncurry G) ∧ (∀ b y, 0 ≤ G b y) ∧
      ∀ᵐ b ∂μ, Returns ν (imageLaw p A b) (G b) ∧
        ∃ (P : Profile ν (G b)) (c k : ℝ → ℝ),
          Strict h (total ν (G b) trim) (superlevel ν (G b)) c k ∧
          TailLaw ν (imageLaw p A b) (G b) h k ∧
          ∀ x, Tendsto (fun n : ℤ ↦ P.levels (x+n*h)) atTop
            (𝓝 (letI := probability hρ hh hA (p := p) b
                scale (imageLaw p A b) (k x))) := by
  obtain ⟨U,P,he⟩ := prepare hρ hh hA ν H μ
  refine ⟨fun b ↦ field U b (axes r),P.meas _,fun b ↦ field_nn _ _ _,?_⟩
  filter_upwards [he,P.positive (axes r)] with b hb hr
  obtain ⟨D,M⟩ := hb
  haveI := probability hρ hh hA (p := p) b
  have g := picture hρ hh hA ν H μ P b
  have hu := cancellation g D M
  have ho := M.outcome
  have eq : total ν (field U b (axes r)) high = superlevel ν (field U b (axes r)) :=
    funext D.profile.strict_mass
  rw [eq] at ho
  exact ⟨hr.2,D.profile,_,_,ho,hu,hu.weak D.profile ho H.span⟩

end EveryPhase

end LatticeRead
end
