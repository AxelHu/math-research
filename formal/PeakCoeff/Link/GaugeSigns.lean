import PeakCoeff.Link.PointwiseGauge
import PeakCoeff.Link.PeakSigns

/-! The common period fixes the asymptotic phase along each residue
class. The phases chosen at opposite frequencies are conjugates even
when their initial witnesses and mixing constants were independent. -/
noncomputable section
namespace PeakLink
open PeakBridge Filter Topology PeakFlat.DiscreteClockWords
  PeakFlat.IdentifyRenewalLimit PeakFlat.SimultaneousPeakGauge

variable {I J : Type*} [Fintype J] {d : I → ℕ} {R : I → Equiv.Perm J}
  {z : ℤ → J → ℂ} {A : ℤ → J → I → ℂ} {θ : ℝ} {i₀ : I}

theorem Gauge.residue_limit (H : Gauge d R z A θ i₀) (hd : 0<d i₀) (n : ℤ) (k : J) :
    Tendsto (fun m : ℕ => z (n+(m:ℤ)*(period d R i₀:ℤ)) k)
      atTop (𝓝 ((θ:ℂ)*H.u n k)) := by
  have he : Tendsto (fun j : ℤ => z j k-(θ:ℂ)*H.u j k) atTop (𝓝 0) := by
    apply nat_to_int
    apply geometric_block_limit _ _ H.D H.D_pos H.σ_pos.le H.σ_lt (B:=H.M)
    intro j
    rw [sub_zero]
    exact H.value j k
  have hp (m : ℕ) : H.u (n+(m:ℤ)*(period d R i₀:ℤ)) k=H.u n k := by
    simpa only [nsmul_eq_mul] using (H.periodic k).nsmul m n
  have ht := he.comp (integer_clock_tendsto n _ (period_pos d R i₀ hd))
  simpa only [Function.comp_def,hp,sub_add_cancel,zero_add] using ht.add_const ((θ:ℂ)*H.u n k)

namespace Presentation
attribute [local instance] PeakFlat.PeakProjectionClock.completeSubmodule
variable {V G : Type*} [Fintype I] [Group G] [NormedAddCommGroup V]
  [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {T : PeakSystem I V}
  (P : Presentation T G) [Fintype (K P.C.time)]

theorem gauge_conj (hc : ∀ x, T.F (-x)=(starRingEnd ℂ) (T.F x))
    {v : peakSpace T}
    (H : Gauge P.duration P.rot (P.value v) (P.edge v) T.θ i₀)
    (K' : Gauge P.duration P.rot (P.value (-v)) (P.edge (-v)) T.θ i₀)
    (n : ℤ) (k : K P.C.time) :
    K'.u n k=(starRingEnd ℂ) (H.u n k) := by
  have he (m : ℤ) : P.value (-v) m k=(starRingEnd ℂ) (P.value v m k) := by
    change T.F ((P.act (P.step^(-m)*k.val) (-v)):V)=_
    rw [map_neg,Submodule.coe_neg,hc]
    rfl
  have ht := K'.residue_limit (P.duration_pos i₀) n k
  have ht' := (Complex.continuous_conj.tendsto _).comp
    (H.residue_limit (P.duration_pos i₀) n k)
  simp only [he] at ht
  simp only [Function.comp_def,map_mul,Complex.conj_ofReal] at ht'
  have h : (T.θ:ℂ) ≠ 0 := by exact_mod_cast T.θ_pos.ne'
  exact mul_left_cancel₀ h (tendsto_nhds_unique ht ht')

end Presentation
end PeakLink
