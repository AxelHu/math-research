import PeakCoeff.Link.ArithmeticLags
import PeakCoeff.Link.PeriodicGauge

/-! Every member of the peak set has its own periodic Fourier
asymptotic with a common positive period. -/
noncomputable section
namespace PeakLink.Presentation
open PeakBridge Filter Topology PeakFlat.DiscreteClockWords PeakFlat.LowPassSchwartz
attribute [local instance] PeakFlat.PeakProjectionClock.completeSubmodule

variable {I V G : Type*} [Fintype I] [Group G] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {T : PeakSystem I V} (P : Presentation T G) [Fintype (K P.C.time)]
  {v : peakSpace T} {i₀ : I} {b : I → peakSpace T}

theorem gauge (hv : P.Peak v) (hb : Offsets b i₀) :
    Nonempty (Gauge P.duration P.rot (P.value v) (P.edge v) T.θ i₀) := by
  obtain ⟨B,L,C,q,hL,hC,hq,hq₁,hB,hA⟩ := P.periodic_edges hv hb
  obtain ⟨D,hD,hP⟩ := P.mixing
  haveI : Nonempty (K P.C.time) := ⟨P.initial⟩
  refine build_gauge T.p P.duration P.rot i₀ T.p_pos T.mass P.duration_pos
    (P.value v) (P.edge v) B T.θ T.θ_pos (fun _ _ => T.bounded _)
    (fun _ _ _ => T.char_unit _ _) (P.anchor_edge hb v) (P.eqn v) (P.height hv)
    hD hP hL hB hC hq hq₁ ?_
  intro n k i
  rw [edge,hb.2]
  exact hA n k i

theorem periodic_center (hb : Offsets b i₀) :
    ∃ L : ℕ, 0<L ∧ ∀ v, P.Peak v → ∃ (u : ℤ → ℂ) (D : ℕ) (M σ : ℝ),
      Function.Periodic u (L:ℤ) ∧ (∀ n, ‖u n‖=1) ∧ 0<D ∧ 0≤M ∧ 0<σ ∧ σ<1 ∧
      ∀ n : ℕ, ‖T.F (P.center (P.step^n) v)-(T.θ:ℂ)*u n‖ ≤ M*σ^(n/D) := by
  refine ⟨period P.duration P.rot i₀,period_pos _ _ _ (P.duration_pos i₀),fun v hv => ?_⟩
  obtain ⟨H⟩ := P.gauge hv hb
  refine ⟨_,_,_,_,H.periodic P.initial,fun n => H.unit n _,H.D_pos,H.M_nonneg,H.σ_pos,H.σ_lt,?_⟩
  intro n
  rw [← P.initial_freq]
  exact H.value n P.initial

end PeakLink.Presentation
