import Heights.Rows

/-! # Projected affine branches and contraction on their common trap -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Heights
open FlagRecovery.Barrier

section Radius

open RowWalk Address Projection
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : I → E →ₗ[ℝ] E} {ρ : ℝ}

def radius (ρ : ℝ) (b : I → E) := (∑ i, ‖b i‖) / (1-ρ)

omit [NormedSpace ℝ E] in
lemma radius_nn (hl : ρ < 1) (b : I → E) : 0 ≤ radius ρ b :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (sub_pos.mpr hl).le

omit [NormedSpace ℝ E] in
lemma enclosed (hρ : 0 ≤ ρ) (hl : ρ < 1) (b : I → E) (i : I)
    {x : ℝ} (hx : x ≤ radius ρ b) :
    ρ * x + ‖b i‖ ≤ radius ρ b := by
  have hh : radius ρ b * (1-ρ) = ∑ i, ‖b i‖ :=
    div_mul_cancel₀ _ (sub_pos.mpr hl).ne'
  have hu : ‖b i‖ ≤ ∑ j, ‖b j‖ := Finset.single_le_sum (f := fun j ↦ ‖b j‖)
    (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ _)
  linarith only [hh,hu,mul_le_mul_of_nonneg_left hx hρ]

lemma coded_bound [FiniteDimensional ℝ E] (hρ : 0 ≤ ρ) (hl : ρ < 1)
    (hA : ∀ i x, ‖A i x‖ ≤ ρ * ‖x‖) (b : I → E) (ω : ℕ → I) :
    ‖coded (affine A b) ω‖ ≤ radius ρ b := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine le_of_tendsto (series_limit hρ hl (affine_dist b hA) ω).norm
    (Eventually.of_forall fun n ↦ ?_)
  induction n generalizing ω with
  | zero =>
    change ‖(0:E)‖ ≤ radius ρ b
    rw [norm_zero]
    exact radius_nn hl _
  | succ n ih =>
    simp only [partialPoint,Address.affine]
    exact (norm_add_le _ _).trans ((add_le_add (hA _ _) le_rfl).trans
      (enclosed hρ hl b _ (ih _)))

end Radius

section Projected

open RowWalk Address Projection Irreducible Matrix
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}
    {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p] {A : L → InvertibleMatrix I}
variable {ρ : ℝ} (hρ : 0 ≤ ρ) (hl : ρ < 1)
    (small : ∀ i x, ‖(A i).val.toEuclideanLin x‖ ≤ ρ * ‖x‖)

def contraction (A : L → InvertibleMatrix I) (Y : Frame I r) (i : L) :=
  (Y.stretch (A i)).toEuclideanLin

def localMap (A : L → InvertibleMatrix I) (b : L → Space I)
    (s : Frame I r × ℝ) (i : L) (x : Space (Fin r)) :=
  contraction A s.1 i x + s.1.read (b i)

omit [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] in
lemma contraction_det (A : L → InvertibleMatrix I) (Y : Frame I r) (i : L) :
    (contraction A Y i).det = Y.jacobian (A i) := by
  rw [contraction,realize_det,Y.stretch_eq]

include small in
omit [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L] in
lemma contraction_bound (Y : Frame I r) (i : L) (x : Space (Fin r)) :
    ‖contraction A Y i x‖ ≤ ρ * ‖x‖ := by
  let Z := Y.evolve (A i)
  have hh := (Y.nonexpanding _).trans (small i (Z.mat.toEuclideanLin x))
  rw [Y.read_step,Z.isometry,show Y.evolve (A i) = Z from rfl,Z.map_back] at hh
  exact hh

include hρ hl small in
omit [MeasurableSpace L] [MeasurableSingletonClass L] in
theorem projected_trap (b : L → Space I) (r : ℕ) :
    Trap (localMap (r := r) A b) (Metric.closedBall 0 (radius ρ b)) ρ := by
  refine ⟨isCompact_closedBall _ _,⟨0,Metric.mem_closedBall_self (radius_nn hl _)⟩,
    fun s i ↦ (contraction A s.1 i).continuous_of_finiteDimensional.add continuous_const,
    ?_,hρ,hl,?_⟩
  · intro s i x hx
    rw [Metric.mem_closedBall,dist_zero_right] at hx ⊢
    exact (norm_add_le _ _).trans ((add_le_add (contraction_bound small s.1 i x)
      (s.1.nonexpanding (b i))).trans (enclosed hρ hl b i hx))
  intro s i x _ y _
  rw [localMap,localMap,dist_add_right,dist_eq_norm,dist_eq_norm,← map_sub]
  exact contraction_bound small _ _ _

end Projected

section Positions

open RowWalk Address Projection Irreducible Matrix
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}
    {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p] {A : L → InvertibleMatrix I}
variable {ρ : ℝ} (hρ : 0 ≤ ρ) (hl : ρ < 1)
    (small : ∀ i x, ‖(A i).val.toEuclideanLin x‖ ≤ ρ * ‖x‖)
variable [MeasurableSpace (Space I)] [BorelSpace (Space I)]
    [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))]
    {ν : Measure (Space (Fin r))} [ν.IsAddHaarMeasure]

def position (A : L → InvertibleMatrix I) (b : L → Space I) (X : Frame I r)
    (ω : ℕ → L) := X.read (coded (Address.affine (fun i ↦ (A i).val.toEuclideanLin) b) ω)

include hρ hl small

lemma position_meas (b : L → Space I) (X : Frame I r) :
    Measurable (position A b X) := by
  exact X.read.continuous_of_finiteDimensional.measurable.comp
    (measurable_coded hρ hl (affine_dist b small)
      (fun i ↦ (A i).val.toEuclideanLin.continuous_of_finiteDimensional.add continuous_const))

omit [MeasurableSpace L] [MeasurableSingletonClass L]
    [MeasurableSpace (Space I)] [BorelSpace (Space I)]
    [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))] in
lemma position_bound (b : L → Space I) (X : Frame I r) (ω : ℕ → L) :
    position A b X ω ∈ Metric.closedBall 0 (radius ρ b) := by
  rw [Metric.mem_closedBall,dist_zero_right]
  exact (X.nonexpanding _).trans (coded_bound hρ hl small b ω)

omit [MeasurableSpace L] [MeasurableSingletonClass L]
    [MeasurableSpace (Space I)] [BorelSpace (Space I)]
    [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))] in
lemma position_step (b : L → Space I) (s : Frame I r × ℝ) (i : L) (ω : ℕ → L) :
    position A b s.1 (Address.prepend i ω) = localMap A b s i (position A b (update A s.1 i) ω) := by
  have hh := coding_rule hρ hl (affine_dist b small)
    (fun i ↦ (A i).val.toEuclideanLin.continuous_of_finiteDimensional.add continuous_const)
  unfold position
  rw [hh,Address.affine,map_add,s.1.read_step]
  rfl

def projected (p : Measure L) (A : L → InvertibleMatrix I) (b : L → Space I)
    (s : Frame I r × ℝ) := (iid p).map (position A b s.1)

def branches (hp : ∀ i, 0 < p.real {i}) (b : L → Space I)
    (ν : Measure (Space (Fin r))) [ν.IsAddHaarMeasure] :
    Images (levels p A r) Prod.snd (projected p A b) ν where
  act := localMap A b
  cont := (projected_trap hρ hl small b r).cont
  push := by
    intro s
    have hQ (Y : Frame I r) := Y.read.continuous_of_finiteDimensional.measurable
    have hm := measurable_coded hρ hl (affine_dist b small)
      (fun i ↦ (A i).val.toEuclideanLin.continuous_of_finiteDimensional.add continuous_const)
    have he (Y : Frame I r) : (iid p).map (position A b Y) =
        ((iid p).map (coded (Address.affine (fun i ↦ (A i).val.toEuclideanLin) b))).map Y.read := by
      rw [Measure.map_map (hQ _) hm]
      rfl
    simp only [projected,he]
    obtain ⟨_,hi⟩ := series_stationary p b hρ hl small
    refine Projection.push (levels p A r) _ (fun t ↦ (Frame.read t.1))
      (fun _ ↦ hQ _) (localMap A b) (fun t i ↦ ((projected_trap hρ hl small b r).cont t i).measurable)
      ?_ (fun _ ↦ hi) _
    intro t i x
    simp only [Address.affine,map_add,t.1.read_step]
    rfl
  expand := by
    rintro ⟨Y,t⟩ i C _
    simp only [levels,directions,Chain.lift,localMap,Row.affine_volume,contraction_det,
      abs_of_pos (Y.jacobian_pos _),rise,add_sub_cancel_left,exp_sub,
      exp_log (Y.jacobian_pos _),exp_log (hp i),mul_div_cancel₀ _ (hp i).ne',le_refl]

end Positions

end Heights
end
