import Heights.Positions

/-! # A common choice of addresses before projecting or translating -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Heights
open FlagRecovery.Barrier

section Transport

open RowWalk Address Projection Irreducible Matrix
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}
    {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p] {A : L → InvertibleMatrix I}
variable {ρ : ℝ} (hρ : 0 ≤ ρ) (hl : ρ < 1)
    (small : ∀ i x, ‖(A i).val.toEuclideanLin x‖ ≤ ρ * ‖x‖)
variable [MeasurableSpace (Space I)] [BorelSpace (Space I)]
    [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))]
    {ν : Measure (Space (Fin r))} [ν.IsAddHaarMeasure]
variable (hp : ∀ i, 0 < p.real {i})

include hρ hl small hp in
set_option maxHeartbeats 720000 in
theorem transport (d : Clock (levels p A r) Prod.snd)
    {B : ℕ → Frame I r × ℝ → Measure (ℕ → L)}
    (R : ∀ m : ℕ, Law (levels p A r) Prod.snd d.M d.D (m:ℝ) (B m))
    (b : L → Space I) (X : Frame I r) :
    Trace ν ((iid p).map (position A b X)) (Metric.closedBall 0 (radius ρ b))
      (fun n ↦ (B n (X,0)).map (position A b X)) := by
  let Z := branches hρ hl small hp b ν
  let K : Set (Space (Fin r)) := Metric.closedBall 0 (radius ρ b)
  let Y := fun (s : Frame I r × ℝ) ↦ position A b s.1
  let W := fun n (s : Frame I r × ℝ) ↦ (B n s).map (Y s)
  have T : Trap Z.act K ρ := projected_trap hρ hl small b r
  have hm (s : Frame I r × ℝ) : Measurable (Y s) := position_meas hρ hl small _ _
  have ht (s : Frame I r × ℝ) (ω : ℕ → L) : Y s ω ∈ K := position_bound hρ hl small b _ _
  have hy (n : ℕ) : Family (levels p A r) Prod.snd d.M d.D (n:ℝ) Z.act K (W n) :=
    image (R n) hm (fun s i ↦ (T.cont s i).measurable) T.compact.measurableSet ht
      (position_step hρ hl small b)
  haveI prob (s : Frame I r × ℝ) : IsProbabilityMeasure (projected p A b s) :=
    Measure.isProbabilityMeasure_map (hm s).aemeasurable
  have hs (s : Frame I r × ℝ) : ∀ᵐ x ∂projected p A b s, x ∈ K :=
    (ae_map_iff (hm s).aemeasurable T.compact.measurableSet).mpr (ae_of_all _ (ht _))
  exact trace_at Z T d hy hs (s := (X,0)) rfl

end Transport

section Application

open RowWalk Address Projection Irreducible Matrix
variable {I : Type*} [Fintype I] [LinearOrder I] {r : ℕ}
    {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p] {A : L → InvertibleMatrix I}
variable {ρ : ℝ} (hρ : 0 ≤ ρ) (hl : ρ < 1)
    (small : ∀ i x, ‖(A i).val.toEuclideanLin x‖ ≤ ρ * ‖x‖)
variable [MeasurableSpace (Space I)] [BorelSpace (Space I)]
    [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))]
    {ν : Measure (Space (Fin r))} [ν.IsAddHaarMeasure]
variable (hp : ∀ i, 0 < p.real {i})

/-- The two cases of the local-law theorem. In the proper case the
critical exponent is stated as convergence of normalized mean log norms. -/
def CriticalModel (p : Measure L) (A : L → InvertibleMatrix I) (r : ℕ) :=
  (0 < r ∧ r < Fintype.card I ∧
    Strong (fun i ↦ forward r (A i)) ∧
    (∃ w, Escape.Proximal (product (fun i ↦ forward r (A i)) w)) ∧ Critical p A r) ∨
  (r = Fintype.card I ∧
    (∑ i, p.real {i} * (log |(A i).val.det| - log (p.real {i})) = 0) ∧
    ∃ i, log |(A i).val.det| - log (p.real {i}) ≠ 0)

include hp in
omit [MeasurableSpace (Space I)] [BorelSpace (Space I)]
    [MeasurableSpace (Space (Fin r))] [BorelSpace (Space (Fin r))] in
lemma clock_of_model (hc : CriticalModel p A r) (X : Frame I r) :
    Nonempty (Clock (levels p A r) Prod.snd) := by
  rcases hc with ⟨hr,hu,hs,hx,h⟩|⟨he,h₁,h₂⟩
  · exact proper_clock hp hr hu hs hx h X
  · exact full_clock hp he h₁ h₂

include hp hρ hl small in
/-- A single finite measure for each frame and integer height, chosen
before the translations. The energy constant is uniform in the frame. -/
theorem simultaneous (hc : CriticalModel p A r) :
    ∃ c : ℝ, 0 < c ∧ ∃ σ : Frame I r → ℕ → Measure (ℕ → L), ∀ X : Frame I r,
      Budget (fun {n} (w : Word L n) ↦ X.jacobian (matrices A w)) (σ X) c ∧
      (∀ n, NoAtoms (σ X n)) ∧
      ∀ b : L → Space I, Trace ν ((iid p).map (position A b X))
        (Metric.closedBall 0 (radius ρ b)) (fun n ↦ (σ X n).map (position A b X)) := by
  by_cases hX : Nonempty (Frame I r)
  · obtain ⟨X₀⟩ := hX
    obtain ⟨d⟩ := clock_of_model hp hc X₀
    haveI : Nonempty L := nonempty_of_isProbabilityMeasure p
    haveI : Nontrivial L := multiple d (X₀,0)
    obtain ⟨q,hq,hq',hb⟩ := atom_gap hp
    choose B R using (fun n : ℕ ↦ addresses d.walk (n:ℝ))
    refine ⟨limitCost d,by unfold limitCost; positivity,fun X n ↦ B n (X,0),fun X ↦
      ⟨?_,fun n ↦ diffuse d.walk (R n) hq hq' (fun _ ↦ hb) (X,0),
        fun b ↦ transport hρ hl small hp d R b X⟩⟩
    exact budget d R (s := (X,0)) rfl _ (fun w ↦ realized hp A w X 0)
  exact ⟨1,one_pos,fun _ _ ↦ 0,fun X ↦ False.elim (hX ⟨X⟩)⟩

end Application

end Heights
end
