import PeakFlat.StoppedFourierDomination
import PeakFlat.ActualMeshRate

/-! Recover the common peak height of every residual state from the
original extremizing frequencies. Their integer clocks are recentered
in a compact annulus before this comparison. -/
noncomputable section
namespace PeakFlat.ClockCommonPeakHeight
open MeasureTheory Filter Topology Finset
open PeakFlat.ActualFourierLaw PeakFlat.ActualMultifrequencyRenewal PeakFlat.ActualMeshRate
  PeakFlat.TransitMarkovKernel PeakFlat.PositiveMarkovPowers PeakFlat.MarkovUniformLanding
  PeakFlat.StoppedFourierDomination
open scoped ENNReal NNReal RealInnerProductSpace
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [Nontrivial V]
variable {K I : Type*} [Fintype I] [Fintype K]

def slot (d : I→ℕ) (R : I→Equiv.Perm K) : State K d→K
  | .inl k => k
  | .inr ⟨i,k,_⟩ => R i k

def lag (d : I→ℕ) : State K d→ℕ
  | .inl _ => 0
  | .inr ⟨_,_,r⟩ => r.val+1

omit [FiniteDimensional ℝ V] [BorelSpace V] [Nontrivial V] [Fintype I] [Fintype K] in
theorem timed_single_clock (ν : Measure V) (d : I→ℕ) (R : I→Equiv.Perm K)
    (ω : ℤ→K→V) (N : ℤ) (m : ℕ) (s : State K d) :
    timedFourier ν {N} d R ω m s=fourier ν (ω (N-m-(lag d s:ℤ)) (slot d R s)) := by
  cases s with
  | inl k => simp [timedFourier,timed,z,lag,slot,sub_eq_add_neg]
  | inr t =>
      obtain ⟨i,k,r⟩ := t
      simp only [timedFourier,timed,z,lag,slot,sum_singleton]
      congr 2
      ring

omit [FiniteDimensional ℝ V] [BorelSpace V] [Nontrivial V] [Fintype I] [Fintype K] in
theorem norm_fourier_eventually_lt_peak (ν : Measure V) [IsProbabilityMeasure ν]
    {b : ℝ} (hb : peakHeight ν<b) :
    ∀ᶠ ξ : V in infinity V,‖fourier ν ξ‖<b :=
  eventually_lt_of_limsup_lt hb ⟨1,eventually_map.mpr (Eventually.of_forall (fourier_norm_le_one ν))⟩

omit [Nontrivial V] in
theorem common_height_from_stopped_extremizers (p : I→ℝ) (A : I→(V→L[ℝ] V)) (b : I→V)
    (ν : Measure V) [IsProbabilityMeasure ν] (hp : ∀ i,0≤p i) (hm : ∑ i,p i=1)
    (hν : ν=∑ i,ENNReal.ofReal (p i) • ν.map (fun x=>A i x+b i))
    (d : I→ℕ) (R : I→Equiv.Perm K) (hd : ∀ i,0<d i)
    (D : ℕ) (hD : ∀ i j,0<power (kernel d R p) D i j)
    (ω : ℕ→ℤ→K→V)
    (hω : ∀ j n k i,(A i).adjoint (ω j n k)=ω j (n-d i) (R i k))
    (N : ℕ→ℕ) (hN : Tendsto N atTop atTop) (k₀ : K)
    (Ω : ℤ→K→V) (hCenter : ∀ n k,Tendsto (fun j=>ω j n k) atTop (𝓝 (Ω n k)))
    (hPeak : Tendsto (fun j=>‖fourier ν (ω j (N j) k₀)‖) atTop (𝓝 (peakHeight ν)))
    (hNorm : ∀ s : State K d,
      Tendsto (fun n : ℕ=>‖Ω ((n:ℤ)-(lag d s:ℤ)) (slot d R s)‖) atTop atTop) (k : K) :
    Tendsto (fun n : ℕ=>‖fourier ν (Ω n k)‖) atTop (𝓝 (peakHeight ν)) := by
  haveI : Nonempty (State K d) := ⟨Sum.inl k₀⟩
  obtain ⟨δ,hδ,hLand⟩ := uniform_landing_of_positive_power (kernel d R p)
    (kernel_nonneg d R p hp) (kernel_row_mass d R p hm) D hD
  let f (n : ℕ) (s : State K d) :=
    ‖fourier ν (Ω ((n:ℤ)-(lag d s:ℤ)) (slot d R s))‖
  have hCap (M : ℝ) (hM : peakHeight ν<M) :
      ∀ᶠ n : ℕ in atTop,∀ s,f n s≤M := by
    refine eventually_all.mpr (fun s=>?_ )
    have H : Tendsto (fun n : ℕ=>Ω ((n:ℤ)-(lag d s:ℤ)) (slot d R s)) atTop (infinity V) :=
      tendsto_comap_iff.mpr (hNorm s)
    exact (H.eventually (norm_fourier_eventually_lt_peak ν hM)).mono (fun _ h=>h.le)
  have hComp (n : ℕ) (M : ℝ) (hM : ∀ s,f n s≤M) :
      M-(M-peakHeight ν)/δ≤f n (Sum.inl k) := by
    let T (j : ℕ) := N j-n
    let w (j : ℕ) (s : State K d) := power (kernel d R p) (T j) (Sum.inl k₀) s
    let x (j : ℕ) (s : State K d) := ‖timedFourier ν {(N j:ℤ)} d R (ω j) (T j) s‖
    have hT : ∀ᶠ j in atTop,D≤T j :=
      (hN.eventually (eventually_ge_atTop (D+n))).mono (fun j hj=>by dsimp [T]; omega)
    have hW : ∀ᶠ j in atTop,(∀ s,0≤w j s) ∧ (∑ s,w j s)=1 ∧ δ≤w j (Sum.inl k) :=
      hT.mono (fun j hj=>⟨fun s=>power_nonnegative _ (kernel_nonneg d R p hp) _ _ s,
        power_rows _ (kernel_row_mass d R p hm) _ _,hLand (T j) hj _ _⟩)
    have hX (s : State K d) : Tendsto (x · s) atTop (𝓝 (f n s)) := by
      apply ((fourier_continuous ν).continuousAt.tendsto.comp
        (hCenter ((n:ℤ)-(lag d s:ℤ)) (slot d R s))).norm.congr'
      filter_upwards [hN.eventually (eventually_ge_atTop n)] with j hj
      have h : ((N j:ℤ)-(T j:ℤ))=(n:ℤ) := by dsimp [T]; omega
      dsimp only [x]
      rw [timed_single_clock,h]
      rfl
    have hStart : ∀ j,‖fourier ν (ω j (N j) k₀)‖≤∑ s,w j s*x j s := by
      intro j
      have H := actual_stopped_fourier_norm p A b ν hp hm hν d R hd (ω j) (hω j)
        {(N j:ℤ)} (T j) (Sum.inl k₀)
      simpa only [timed_single_clock,lag,slot,Nat.cast_zero,sub_zero,w,x] using H
    exact positive_landing_limit_comparison w x (f n) _ (Sum.inl k) hδ hM hW hX hPeak
      (Eventually.of_forall hStart)
  apply tendsto_order.mpr
  constructor
  · intro q hq
    let ε := (peakHeight ν-q)*δ/2
    have he : 0<ε := half_pos (mul_pos (sub_pos.mpr hq) hδ)
    have he' : ε/δ=(peakHeight ν-q)/2 := by dsimp [ε]; field_simp
    filter_upwards [hCap (peakHeight ν+ε) (lt_add_of_pos_right _ he)] with n hn
    have h := hComp n (peakHeight ν+ε) hn
    rw [add_sub_cancel_left,he'] at h
    change q<f n (Sum.inl k)
    linarith only [hq,h,he]
  · intro q hq
    filter_upwards [hCap ((peakHeight ν+q)/2) (by linarith only [hq])] with n hn
    change f n (Sum.inl k)<q
    linarith only [hn (Sum.inl k),hq]

#print axioms common_height_from_stopped_extremizers
end PeakFlat.ClockCommonPeakHeight
