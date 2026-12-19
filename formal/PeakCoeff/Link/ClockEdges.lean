import PeakCoeff.Link.StoppedGap

/-! Attach the same finite clock to every peak. Its labels use the
primal group. The Fourier recursions are evaluated upstairs in V. -/
noncomputable section
namespace PeakLink.Presentation
open PeakBridge Filter Topology PeakFlat.ClockFrequencyOrbit PeakFlat.DiscreteClockWords
  PeakFlat.DiscreteRotationGeneration PeakFlat.LowPassSchwartz
  PeakFlat.TransitMarkovKernel PeakFlat.PositiveMarkovPowers
attribute [local instance] PeakFlat.PeakProjectionClock.completeSubmodule

variable {I V G : Type*} [Fintype I] [Group G] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {T : PeakSystem I V} (P : Presentation T G)

theorem generated (a : G) : ∃ w, wordGroup P.gen w=a := by
  let H := Subgroup.closure (Set.range P.gen)
  have h (x : G) (hx : x ∈ P.C.S) : x ∈ H := by
    rw [P.gen_closure] at hx
    exact (show Submonoid.closure (Set.range P.gen) ≤ H.toSubmonoid from
      Submonoid.closure_le.mpr Subgroup.subset_closure) hx
  obtain ⟨d,hd,had⟩ := P.C.clear a
  apply wordGroup_mem_closure
  have hu := H.mul_mem (h _ had) (H.inv_mem (h _ hd))
  rwa [mul_inv_cancel_right] at hu

theorem duration_pos (i : I) : 0 < P.duration i := by
  have h := P.gen_time i
  rw [P.duration_eq] at h
  omega

abbrev stateFin : Fintype (K P.C.time) :=
  (show {g | P.C.time g = 0}.Finite from
    (P.C.finite 0 0).subset (fun _ hg => ⟨le_of_eq (Eq.symm hg),le_of_eq hg⟩)).fintype

def initial : K P.C.time := ⟨1,P.C.time_one⟩

def rot (i : I) : Equiv.Perm (K P.C.time) :=
  label P.C.time P.C.time_one P.C.time_mul P.step P.step_time
    (P.gen i) (P.duration i) (P.duration_eq i)

def freq (v : peakSpace T) : ℤ → K P.C.time → peakSpace T :=
  omega P.S.rep P.step v P.C.time

def value (v : peakSpace T) (n : ℤ) (k : K P.C.time) : ℂ := T.F (P.freq v n k)

def edge (v : peakSpace T) (n : ℤ) (k : K P.C.time) (i : I) : ℂ :=
  T.c i (P.freq v n k)

theorem shift (v : peakSpace T) (n : ℤ) (k : K P.C.time) (i : I) :
    T.L i (P.freq v n k) = (P.freq v (n-P.duration i) (P.rot i k) : V) := by
  rw [← P.gen_action]
  exact congrArg Subtype.val (clock_adjoint_shift P.S.rep P.step v P.C.time
    P.C.time_one P.C.time_mul P.step_time P.gen P.duration P.duration_eq n k i)

theorem eqn (v : peakSpace T) (n : ℤ) (k : K P.C.time) :
    ∑ i, (T.p i : ℂ)*(P.edge v n k i*P.value v (n-P.duration i) (P.rot i k))=P.value v n k := by
  simpa only [value,edge,P.shift] using T.eqn (P.freq v n k)

theorem height {v : peakSpace T} (hv : P.Peak v) (k : K P.C.time) :
    Tendsto (fun n : ℕ => ‖P.value v n k‖) atTop (𝓝 T.θ) := by
  have ht : Tendsto (fun n : ℕ => P.C.time (k.val⁻¹*P.step^n)) atTop atTop := by
    simp only [P.C.time_mul,P.C.time_inv,k.property,neg_zero,zero_add]
    exact P.step_large
  simpa only [value,freq,omega,center,act,mul_inv_rev,inv_inv,zpow_neg,zpow_natCast] using
    (P.universal_peak hv ht).2

theorem initial_freq (v : peakSpace T) (n : ℕ) :
    (P.freq v n P.initial : V)=P.center (P.step^n) v := by
  simp only [freq,omega,initial,center,act,zpow_neg,zpow_natCast,mul_one]

theorem mixing [Fintype (K P.C.time)] : ∃ D : ℕ, 0<D ∧
    ∀ i j, 0 < power (kernel P.duration P.rot T.p) D i j := by
  obtain ⟨D,hD,h⟩ := discrete_clock_transit_positive P.C.time P.C.time_one P.C.time_mul
    P.step P.step_time P.duration P.gen P.duration_eq P.generated P.duration_pos T.p T.p_pos
  exact ⟨D,hD,h D le_rfl⟩

/-- As in the paper we use the fixed point of one letter as origin. -/
def Offsets (b : I → peakSpace T) (i₀ : I) : Prop :=
  b i₀=0 ∧ ∀ i, ∀ x : peakSpace T, T.c i x=phase x (b i)

end PeakLink.Presentation
