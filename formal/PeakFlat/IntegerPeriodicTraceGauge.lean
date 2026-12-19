import PeakFlat.CompletedTraceGauge

/-! Extend the exponentially accurate periodic gauge from its
eventual natural-clock tail to every integer clock time. -/
noncomputable section
namespace PeakFlat.IntegerPeriodicTraceGauge
open Filter Topology PeakFlat.CompletedTraceGauge PeakFlat.PhaseIntegerDistance

private theorem nat_period_mod (g : ℕ→ℂ) (L : ℕ) (hg : Function.Periodic g L) (n : ℕ) :
    g (n%L)=g n := by
  have H (a q : ℕ) : g (a+q*L)=g a := by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.succ_mul,←Nat.add_assoc,hg,ih]
  rw [←H (n%L) (n/L),Nat.mul_comm (n/L),Nat.mod_add_div]

theorem integer_periodic_extension
    (F : ℤ→ℂ) (g : ℕ→ℂ) (N L : ℕ)
    (hg : Function.Periodic g L) (hUnit : ∀ n,‖g n‖=1)
    {C q : ℝ} (hq : 0≤q) (hq₁ : q<1)
    (hNear : ∀ n : ℕ,dist (F ((N:ℤ)+n)) (g n)≤C*q^n) :
    ∃ b : ℤ→ℂ, Function.Periodic b (L:ℤ) ∧ (∀ n,‖b n‖=1) ∧
      (∀ n : ℕ,dist (F ((N:ℤ)+n)) (b ((N:ℤ)+n))≤C*q^n) ∧
      Tendsto (fun n : ℤ=>F n-b n) atTop (𝓝 0) := by
  let b (n : ℤ) := g (((n-(N:ℤ))%(L:ℤ)).toNat)
  have hp : Function.Periodic b (L:ℤ) := by
    intro n
    unfold b
    rw [show n+(L:ℤ)-(N:ℤ)=(n-(N:ℤ))+(L:ℤ) by ring,Int.add_emod_right]
  have hb (n : ℕ) : b ((N:ℤ)+n)=g n := by
    dsimp only [b]
    rw [add_sub_cancel_left,←Int.natCast_mod,Int.toNat_natCast,nat_period_mod g L hg]
  have he (n : ℕ) : dist (F ((N:ℤ)+n)) (b ((N:ℤ)+n))≤C*q^n := by rw [hb]; exact hNear n
  refine ⟨b,hp,fun n=>hUnit _,he,?_⟩
  let r (n : ℤ) := (n-(N:ℤ)).toNat
  have hr : Tendsto r atTop atTop := by
    apply tendsto_atTop.mpr
    intro m
    exact (eventually_ge_atTop ((N:ℤ)+m)).mono (fun n hn=>by dsimp [r]; omega)
  have hQ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq₁).comp hr).const_mul C
  rw [mul_zero] at hQ
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [eventually_ge_atTop (N:ℤ),hQ.eventually_lt_const hε] with n hn h
  have H : (N:ℤ)+(r n:ℤ)=n := by dsimp [r]; omega
  have H' := he (r n)
  rw [H,dist_eq_norm] at H'
  simpa only [dist_zero_right] using H'.trans_lt h

theorem integer_periodic_gauge_of_completed_trace
    (f : ℤ→ℝ) (L D : ℕ) (hL : 0<L) (hD : 0<D)
    (trace : ℕ→ℝ) (hLattice : ∀ n,∃ k : ℤ,trace n=(k:ℝ)/(D:ℝ))
    {C q : ℝ} (hC : 0≤C) (hq : 0≤q) (hq₁ : q<1)
    (hError : ∀ᶠ n : ℕ in atTop, |(f n-f ((n:ℤ)+L))-trace n|≤C*q^n)
    (hSq : Summable (fun n : ℕ=>‖phase (f n-f ((n:ℤ)+L))-1‖^2)) :
    ∃ (N : ℕ) (b : ℤ→ℂ), Function.Periodic b (L:ℤ) ∧ (∀ n,‖b n‖=1) ∧
      (∀ n : ℕ,dist (phase (f ((N:ℤ)+n))) (b ((N:ℤ)+n))
        ≤ ((2*Real.pi*C)/(1-q^L))*q^n) ∧
      Tendsto (fun n : ℤ=>phase (f n)-b n) atTop (𝓝 0) := by
  have hE : ∀ᶠ n : ℕ in atTop,|(f n-f (n+L:ℕ))-trace n|≤C*q^n := by
    simpa only [Nat.cast_add] using hError
  have hS : Summable (fun n : ℕ=>‖phase (f n-f (n+L:ℕ))-1‖^2) := by
    simpa only [Nat.cast_add] using hSq
  obtain ⟨N,g,hg,hUnit,hNear⟩ := periodic_phase_of_completed_trace (fun n : ℕ=>f n)
    L D hL hD trace hLattice hC hq hq₁ hE hS
  have hN (n : ℕ) : dist (phase (f ((N:ℤ)+n))) (g n)≤((2*Real.pi*C)/(1-q^L))*q^n := by
    simpa only [Nat.cast_add,div_mul_eq_mul_div] using hNear n
  obtain ⟨b,hp,hb,herr,ht⟩ := integer_periodic_extension (fun n=>phase (f n)) g N L hg hUnit hq hq₁ hN
  exact ⟨N,b,hp,hb,herr,ht⟩

#print axioms integer_periodic_gauge_of_completed_trace
end PeakFlat.IntegerPeriodicTraceGauge
