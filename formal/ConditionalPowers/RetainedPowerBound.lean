import ConditionalPowers.FavorableResidue
import ConditionalPowers.RetainedCopies
import ConditionalPowers.OffsetRates
import ConditionalPowers.OffsetIteration
import ConditionalPowers.HistoryCounting
import Mathlib.Tactic

/-! Finite-offset union for the genuine retained power. The power
bound is for the original mass, not a probability obtained by
renormalizing after deletion. The one-offset estimates are supplied
by the backward Gaussian iteration on the actual histories. -/
noncomputable section
namespace ConditionalPowers.RetainedPowerBound
open Finset Real Metric DyadicEnergy PowerExpansion NormalizedCopies RetainedCopies
open OffsetRates OffsetIteration HistoryCounting FavorableResidue
open scoped ENNReal
variable {V I T R : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Fintype I] [Fintype T] [Fintype R]
  [Nonempty R] [DecidableEq R]

omit [Fintype T] [Nonempty R] [DecidableEq R] in
/-- A fixed offset may have its own finite history state type. The
arrays below carry the probabilities, conditional terminal hit mass,
and Gaussian potentials of those histories. -/
theorem offset_events_from_history {X : Type*} [Fintype X]
    (K : ℕ→X→X→ℝ) (p : ℕ→X→ℝ) (H : ℕ→X→ℝ)
    (good : ℕ→X→Bool) (cnt : ℕ→X→ℕ) (C θ : ℝ)
    (hC : 0≤C) (hθ : 0<θ) (hθ1 : θ≤1)
    (hp : ∀ n i,0≤p n i) (hH : ∀ n i,0≤H n i)
    (hrec : ∀ n j,p (n+1) j=∑ i,p n i*K n i j)
    (h0 : ∀ i,cnt 0 i=0)
    (hcnt : ∀ n i j,K n i j≠0 → cnt (n+1) j=cnt n i+(if good n i then 1 else 0))
    (hstep : ∀ n i,∑ j,K n i j*H (n+1) j≤
      C*(if good n i then θ else 1)*H n i)
    (hinit : ∑ i,p 0 i*H 0 i≤1) (n m : ℕ)
    (L : X→ℝ) (hL : ∀ i,L i≤C*H n i)
    (W : Type*) [Fintype W] (weight : W→ℝ) (G : Finset W)
    (hEvents : (∑ w∈G,weight w)≤∑ i with m≤cnt n i,p n i*L i) :
    (∑ w∈G,weight w)≤C^(n+1)*θ^m :=
  hEvents.trans (offset_event_bound K p H good cnt C θ hC hθ hθ1 hp hH hrec h0 hcnt
    hstep hinit n m L hL)

/-- Each endpoint tuple chooses its favorable residue after all
copies have been checked for retention. A union bound costs only
the number of offsets, not cells, histories, or copied tuples. -/
theorem retained_power_offset_union (p : I→ℝ) (hp : ∀ i,0≤p i)
    (keep : I→Bool) (Z : I→V) (q : ℕ) (hq : 0<q) (y : V) (r : ℝ)
    (bad : I→T→ℝ) (hBad : ∀ i t,0≤bad i t) {γ : ℝ}
    (hΓ : ∀ i,keep i=true → ∑ t,bad i t≤γ*Fintype.card T)
    (offset : T→R) (G : R→Finset (Fin q→I))
    (hG : ∀ w s, (∀ j,keep (w j)=true) →
      dist (normalizedPosition (fun (_ : Fin q) i=>Z i) w) ((sqrt (q:ℝ))⁻¹ • y)≤
        (sqrt (q:ℝ))⁻¹*r →
      (1-2*γ)*Fintype.card T/(Fintype.card R:ℝ) ≤
        (∑ t with offset t=s, if 2*(∑ j,bad (w j) t)≤(q:ℝ) then (1:ℝ) else 0) →
      w∈G s)
    (B : ℝ) (hB : ∀ s,(∑ w∈G s,∏ j,p (w j))≤B) :
    atomic (fun w : Fin q→I=>∏ j,keepWeight (fun i=>ENNReal.ofReal (p i)) keep (w j))
      (powerPosition Z) (closedBall y r) ≤ ENNReal.ofReal ((Fintype.card R:ℝ)*B) := by
  classical
  let P (w : Fin q→I) : ℝ := ∏ j,p (w j)
  have hP : ∀ w,0≤P w := fun w=>Finset.prod_nonneg (fun j _=>hp (w j))
  let E := univ.filter (fun w : Fin q→I=>dist (powerPosition Z w) y≤r ∧ ∀ j,keep (w j)=true)
  have hCover (w : Fin q→I) (hw : w∈E) : ∃ s,w∈G s := by
    have h := (Finset.mem_filter.mp hw).2
    letI : Nonempty (Fin q) := ⟨⟨0,hq⟩⟩
    obtain ⟨s,hs⟩ := favorable_residue (fun j t=>bad (w j) t)
      (fun j t=>hBad (w j) t) (fun j=>hΓ _ (h.2 j)) offset
    refine ⟨s,hG w s h.2 ((normalized_ball_rescale Z q hq w y r).mp h.1) ?_⟩
    simpa only [Fintype.card_fin] using hs
  have hEnd := cover_offset_mass P hP E G hCover hB
  rw [retained_ball_mass]
  change (∑ w∈E,∏ j,ENNReal.ofReal (p (w j)))≤_
  have hProd (w : Fin q→I) : (∏ j,ENNReal.ofReal (p (w j)))=ENNReal.ofReal (P w) :=
    (ENNReal.ofReal_prod_of_nonneg (fun j _=>hp (w j))).symm
  simp only [hProd,← ENNReal.ofReal_sum_of_nonneg (fun w _=>hP w)]
  exact ENNReal.ofReal_le_ofReal hEnd

omit [Fintype R] [Nonempty R] [DecidableEq R] [Fintype I] [Fintype T] in
theorem offsets_uniform_power (N : ℕ) (len hits : R→ℕ) {M h L γ η C J : ℝ}
    (hM : 0<M) (hh : 0<h) (hC : 1≤C) (hJ : 0<J) (hη : 0<η)
    (hγ : 0≤γ) (hL : 0≤L-η) (hNt : log M≤J*((N:ℝ)+1))
    (hn : ∀ r,(len r:ℝ)≤(N:ℝ)/h)
    (hm : ∀ r,(1-2*γ)*(N:ℝ)/h-1≤(hits r:ℝ))
    (hLoss : log C/(h*J)<η/4) (hMargin : 2*L*γ<η/4) (r : R) :
    C^(len r+1) * (exp (-(h*J)*(L-η/3)))^(hits r) ≤
      (C*exp ((h*J)*(L-η/3))*exp (J*(L-η)))*M^(-(L-η)) := by
  have hLam : 0≤L-η/3 := by linarith
  have H := offset_bound_exponent (len r) (hits r) (N:=(N:ℝ)) (by positivity)
    hh hC hJ hη hγ hLam (hn r) (hm r) hLoss hMargin
  refine H.trans ?_
  rw [mul_assoc (C*exp ((h*J)*(L-η/3)))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [neg_mul] using (residual_time_power N hM hL hNt)

/-- The genuine retained convolution gets the manuscript's full
power of M once the actual fixed-offset history costs are proved.
The exponent is not weakened by the finite union or the residual
time. This does not supply the geometric inputs to those costs. -/
theorem retained_power_quantitative (p : I→ℝ) (hp : ∀ i,0≤p i)
    (keep : I→Bool) (Z : I→V) (q : ℕ) (hq : 0<q) (y : V) (r : ℝ)
    (bad : I→T→ℝ) (hBad : ∀ i t,0≤bad i t) {γ : ℝ}
    (hΓ : ∀ i,keep i=true → ∑ t,bad i t≤γ*Fintype.card T)
    (offset : T→R) (G : R→Finset (Fin q→I))
    (hG : ∀ w s, (∀ j,keep (w j)=true) →
      dist (normalizedPosition (fun (_ : Fin q) i=>Z i) w) ((sqrt (q:ℝ))⁻¹ • y)≤
        (sqrt (q:ℝ))⁻¹*r →
      (1-2*γ)*Fintype.card T/(Fintype.card R:ℝ) ≤
        (∑ t with offset t=s, if 2*(∑ j,bad (w j) t)≤(q:ℝ) then (1:ℝ) else 0) →
      w∈G s)
    (len hits : R→ℕ) {M h L η C J : ℝ}
    (hM : 0<M) (hh : 0<h) (hC : 1≤C) (hJ : 0<J) (hη : 0<η)
    (hγ : 0≤γ) (hL : 0≤L-η) (hNt : log M≤J*((Fintype.card T:ℝ)+1))
    (hn : ∀ s,(len s:ℝ)≤(Fintype.card T:ℝ)/h)
    (hm : ∀ s,(1-2*γ)*(Fintype.card T:ℝ)/h-1≤(hits s:ℝ))
    (hLoss : log C/(h*J)<η/4) (hMargin : 2*L*γ<η/4)
    (hCost : ∀ s,(∑ w∈G s,∏ j,p (w j))≤
      C^(len s+1)*(exp (-(h*J)*(L-η/3)))^(hits s)) :
    atomic (fun w : Fin q→I=>∏ j,keepWeight (fun i=>ENNReal.ofReal (p i)) keep (w j))
      (powerPosition Z) (closedBall y r) ≤
        ENNReal.ofReal ((Fintype.card R:ℝ)*
          ((C*exp ((h*J)*(L-η/3))*exp (J*(L-η)))*M^(-(L-η)))) :=
  retained_power_offset_union p hp keep Z q hq y r bad hBad hΓ offset G hG _ <|
    fun s => (hCost s).trans (offsets_uniform_power (Fintype.card T) len hits
      hM hh hC hJ hη hγ hL hNt hn hm hLoss hMargin s)

#print axioms offset_events_from_history
#print axioms retained_power_offset_union
#print axioms offsets_uniform_power
#print axioms retained_power_quantitative
end ConditionalPowers.RetainedPowerBound
