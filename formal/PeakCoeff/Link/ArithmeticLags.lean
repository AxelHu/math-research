import PeakCoeff.Link.ClockEdges
import PeakCoeff.Link.AnchorPeriod

/-! For a fixed zero-offset anchor the period is independent of the
chosen peak, and so is the actual difference operator on offsets.
The lags are proved first in l² and then exponentially small. -/
noncomputable section
namespace PeakLink.Presentation
open PeakBridge Filter Topology PeakFlat.DiscreteClockWords PeakFlat.LowPassSchwartz
  PeakFlat.RenewalWordSummability PeakFlat.ActualNeutralClockLag
  PeakFlat.PeriodicEdgesFromTraces PeakFlat.NeutralWordPhaseLag PeakFlat.LocalizedDiscreteClock
attribute [local instance] PeakFlat.PeakProjectionClock.completeSubmodule

variable {I V G : Type*} [Fintype I] [Group G] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {T : PeakSystem I V} (P : Presentation T G) [Fintype (K P.C.time)]
  {v : peakSpace T} {i₀ : I} {b : I → peakSpace T}

theorem edge_summable (v : peakSpace T) (k : K P.C.time) (i : I) :
    Summable (fun n : ℕ => ‖P.edge v n k i*P.value v ((n:ℤ)-P.duration i) (P.rot i k) -
      P.value v n k‖^2) :=
  renewal_edge_summable T.p P.duration P.rot (P.value v) (P.edge v) T.mass T.p_pos
    (fun _ _ => T.bounded _) (fun _ _ _ => T.char_unit _ _) (P.eqn v) k i

omit [Fintype (K P.C.time)] in
theorem anchor_edge (hb : Offsets b i₀) (v : peakSpace T) (n : ℤ) (k : K P.C.time) :
    P.edge v n k i₀=1 := by
  rw [edge,hb.2,hb.1]
  simp [phase]

theorem lag_square (hv : P.Peak v) (hb : Offsets b i₀) (k : K P.C.time) (i : I) :
    Summable (fun n : ℕ => ‖PeakFlat.PhaseIntegerDistance.phase
      (-phaseLag (P.freq v) b (period P.duration P.rot i₀) k i n)-1‖^2) := by
  let w := anchorWord P.rot i₀
  let m := wordDuration P.duration ([i]++w)
  have ht : Tendsto (fun n : ℕ => n-m) atTop atTop := by
    refine tendsto_atTop.mpr (fun u => ?_)
    filter_upwards [eventually_ge_atTop (u+m)] with n hu
    omega
  have hc : T.θ/2<T.θ := half_lt_self T.θ_pos
  have hr : ∀ᶠ n : ℕ in atTop, T.θ/2≤‖P.value v ((n:ℤ)-m) (P.rot i k)‖ := by
    filter_upwards [((P.height hv (P.rot i k)).comp ht).eventually_const_lt hc,
      eventually_ge_atTop m] with n hn hm
    rw [← Nat.cast_sub hm]
    exact hn.le
  have h := neutral_return_phase_lag P.duration P.rot (P.value v) (P.edge v)
    (fun n => inner ℝ (b i) (P.freq v n k)) i k w (fun _ _ _ => T.char_unit _ _)
    (P.edge_summable v) (anchor_return P.rot i₀)
    (repeat_phase P.duration P.rot i₀ (P.edge v) (P.anchor_edge hb v) _)
    (fun n => (hb.2 i _).trans (phase_of_inner _ _)) (half_pos T.θ_pos) hr
  simpa only [phaseLag,neg_sub,period,w] using h

theorem lag_lattice (hv : P.Peak v) (hb : Offsets b i₀) (k : K P.C.time) (i : I) :
    let f := phaseLag (P.freq v) b (period P.duration P.rot i₀) k i
    Summable (fun n : ℕ => |f n-(round (f n):ℝ)|^2) := by
  let f := phaseLag (P.freq v) b (period P.duration P.rot i₀) k i
  apply PeakFlat.PhaseIntegerDistance.nearest_integer_square_summable f
  convert P.lag_square hv hb k i using 1
  funext n
  have H := PeakFlat.CompletedTraceGauge.phase_dist_eq (f n) 0
  have H' := PeakFlat.CompletedTraceGauge.phase_dist_eq 0 (f n)
  rw [dist_comm] at H'
  simp only [PeakFlat.PhaseIntegerDistance.phase,Complex.ofReal_zero,zero_mul,Complex.exp_zero,
    sub_zero,zero_sub] at H H'
  exact congrArg (·^2) (H.symm.trans H')

theorem lag_geometric (hv : P.Peak v) (hb : Offsets b i₀) (k : K P.C.time) (i : I) :
    let f := phaseLag (P.freq v) b (period P.duration P.rot i₀) k i
    ∃ q C : ℝ, 0<q ∧ q<1 ∧ 0≤C ∧ ∀ᶠ n : ℕ in atTop, |f n-(round (f n):ℝ)| ≤ C*q^n :=
  rounding_error_geometric (actual_lag_finite_shifts P.S.rep P.step v b P.C.time k i _)
    (P.lag_lattice hv hb k i)

theorem periodic_edges (hv : P.Peak v) (hb : Offsets b i₀) :
    positivePeriodicEdges (P.freq v) b := by
  have hp := period_pos P.duration P.rot i₀ (P.duration_pos _)
  obtain ⟨q,hq,hq₁,hT⟩ := clock_lags_geometric P.S.rep P.step v b P.C.time _ hp
    (P.lag_lattice hv hb)
  exact actual_periodic_edges_of_trace_certificates (P.freq v) b _ hp hq hq₁
    (P.lag_square hv hb) hT

end PeakLink.Presentation
