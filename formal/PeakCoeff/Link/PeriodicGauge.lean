import PeakCoeff.Link.AnchorPeriod

/-! A positive periodic edge model, a primitive renewal kernel and an
anchor force a periodic approximation to the *actual* Fourier values.
The period comes from the anchor alone. All times in the letter
equations are integral, so short paths may cross the origin. -/
noncomputable section
namespace PeakLink
open PeakFlat.RenewalWordSummability PeakFlat.RealizedGaugeCocycle
  PeakFlat.SimultaneousPeakGauge PeakFlat.ActualGaugedRenewalMixing
  PeakFlat.TransitMarkovKernel PeakFlat.PositiveMarkovPowers
  PeakFlat.FiniteStationaryProbability PeakFlat.IdentifyRenewalLimit
  PeakFlat.PrimitiveMarkovBlocks Filter Topology

variable {I J : Type*} [Fintype J]

structure Gauge (d : I → ℕ) (R : I → Equiv.Perm J)
    (z : ℤ → J → ℂ) (A : ℤ → J → I → ℂ) (θ : ℝ) (i₀ : I) where
  u : ℤ → J → ℂ
  unit : ∀ n k, ‖u n k‖=1
  periodic : ∀ k, Function.Periodic (u · k) (period d R i₀ : ℤ)
  M : ℝ
  σ : ℝ
  D : ℕ
  M_nonneg : 0 ≤ M
  σ_pos : 0 < σ
  σ_lt : σ < 1
  D_pos : 0 < D
  value : ∀ (n : ℕ) k, ‖z n k-(θ:ℂ)*u n k‖ ≤ M*σ^(n/D)
  C : ℝ
  q : ℝ
  C_nonneg : 0 ≤ C
  q_pos : 0 < q
  q_lt : q < 1
  edge : ∀ (n : ℕ) k i,
    ‖A ((n:ℤ)+1) k i*u ((n:ℤ)+1-d i) (R i k)-u ((n:ℤ)+1) k‖ ≤ C*q^n

theorem nat_to_int {E : Type*} [TopologicalSpace E] {f : ℤ → E} {x : E}
    (h : Tendsto (fun n : ℕ => f n) atTop (𝓝 x)) : Tendsto f atTop (𝓝 x) := by
  have ht : Tendsto Int.toNat atTop atTop := by
    refine tendsto_atTop.mpr (fun n => ?_)
    filter_upwards [eventually_ge_atTop (n:ℤ)] with m hm
    omega
  refine (h.comp ht).congr' ?_
  filter_upwards [eventually_ge_atTop (0:ℤ)] with n hn
  simp only [Function.comp_apply,Int.toNat_of_nonneg hn]

theorem periodic_constant {f : ℤ → ℂ} {c : ℂ} {L : ℕ} (hL : 0<L)
    (hp : Function.Periodic f (L:ℤ))
    (h : Tendsto (fun n => c-f n) atTop (𝓝 0)) (n : ℤ) : f n=c := by
  have ht := h.comp (integer_clock_tendsto n L hL)
  have he (m : ℕ) : f (n+(m:ℤ)*(L:ℤ))=f n := by
    simpa only [nsmul_eq_mul] using hp.nsmul m n
  simp only [Function.comp_def,he] at ht
  exact (sub_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds ht)).symm

variable [Fintype I] [Nonempty J]

theorem build_gauge (p : I → ℝ) (d : I → ℕ) (R : I → Equiv.Perm J) (i₀ : I)
    (hp : ∀ i, 0<p i) (hm : ∑ i,p i=1) (hd : ∀ i,0<d i)
    (z : ℤ → J → ℂ) (A B : ℤ → J → I → ℂ) (θ : ℝ) (hθ : 0<θ)
    (hz : ∀ n k, ‖z n k‖≤1) (ha : ∀ n k i, ‖A n k i‖=1) (h₀ : ∀ n k, A n k i₀=1)
    (hr : ∀ n k, ∑ i, (p i:ℂ)*(A n k i*z (n-d i) (R i k)) = z n k)
    (ht : ∀ k, Tendsto (fun n : ℕ => ‖z n k‖) atTop (𝓝 θ))
    {D : ℕ} (hD : 0<D) (hP : ∀ i j, 0 < power (kernel d R p) D i j)
    {L : ℕ} (hL : 0<L) (hb : ∀ k i, Function.Periodic (fun n => B n k i) (L:ℤ))
    {C q : ℝ} (hC : 0≤C) (hq : 0<q) (hq₁ : q<1)
    (hA : ∀ (n : ℕ) k i, ‖A ((n:ℤ)+1) k i-B ((n:ℤ)+1) k i‖ ≤ C*q^n) :
    Nonempty (Gauge d R z A θ i₀) := by
  have hApp (k : J) (i : I) : Tendsto (fun n : ℤ => A n k i-B n k i) atTop (𝓝 0) := by
    apply nat_to_int
    have hTail : Tendsto (fun n : ℕ => A ((n:ℤ)+1) k i-B ((n:ℤ)+1) k i) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => hA n k i) (by simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hq₁).const_mul C)
    exact (tendsto_add_atTop_iff_nat 1).mp (by simpa only [Nat.cast_add,Nat.cast_one] using hTail)
  have hb₀ (n : ℤ) (k : J) : B n k i₀=1 :=
    periodic_constant hL (hb k i₀) (by simpa only [h₀] using hApp k i₀) n
  obtain ⟨u,_,_,hu,_,hg⟩ := realized_unit_cocycle z θ hθ hz
    (fun k => nat_to_int (ht k)) d R A B L hL hb hApp
    (renewal_edge_summable p d R z A hm hp hz ha hr)
  let P := kernel d R p
  obtain ⟨π,hπ,hπSum,hπInv⟩ := finite_stationary_probability P
    (kernel_nonneg d R p (fun i => (hp i).le)) (kernel_row_mass d R p hm)
  obtain ⟨c,E,σ,hE,hσ,hσ₁,hConv⟩ := gauged_renewal_mixes p d R hd (fun i => (hp i).le) hm
    z u A B hz hu hg (fun n k => (hr n k).symm) hC hq.le hq₁ hA (power P D) π hπ hπSum hP
    (power_rows P (kernel_row_mass d R p hm) D) (power_stationary P π hπInv D)
    D hD (power_step_eq_iterate P D)
  have hc : ‖c‖=θ := by
    let k : J := Classical.choice ‹Nonempty J›
    have h := (geometric_block_limit (fun n : ℕ => z n k/u n k) c D hD
      hσ.le hσ₁ (fun n => hConv n k)).norm
    simp only [norm_div,hu,div_one] at h
    exact tendsto_nhds_unique h (ht k)
  let s := c/(θ:ℂ)
  have hs : ‖s‖=1 := by
    simp [s,hc,Complex.norm_real,Real.norm_of_nonneg hθ.le,hθ.ne']
  let v (n : ℤ) (k : J) := u n k*s
  have hv (n : ℤ) (k : J) : ‖v n k‖=1 := by simp only [v,norm_mul,hu,hs,one_mul]
  have hv' (n : ℤ) (k : J) (i : I) : v n k=B n k i*v (n-d i) (R i k) := by
    simpa only [v,mul_assoc] using congrArg (·*s) (hg n k i)
  refine ⟨v,hv,period_gauge d R i₀ v B hb₀ hv',E,σ,D,hE,hσ,hσ₁,hD,?_,C,q,hC,hq,hq₁,?_⟩
  · intro n k
    have hu₀ : u n k ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
    have he : z n k-(θ:ℂ)*v n k=(z n k/u n k-c)*u n k := by
      have ht' : (θ:ℂ) ≠ 0 := by exact_mod_cast hθ.ne'
      unfold v s
      field_simp
    rw [he,norm_mul,hu,mul_one]
    exact hConv n k
  · intro n k i
    rw [hv' ((n:ℤ)+1) k i,← sub_mul,norm_mul,hv,mul_one]
    exact hA n k i

end PeakLink
