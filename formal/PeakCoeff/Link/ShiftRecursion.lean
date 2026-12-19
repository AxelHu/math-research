import PeakCoeff.Link.PointwiseGauge
import PeakCoeff.Link.CylinderEstimate

/-! Work directly with the Fourier equation at a displaced frequency.
A single edge error and the errors at all children suffice. In particular
the near-peak shape can be estimated without a choice of address model. -/
noncomputable section
namespace PeakLink
open PeakBridge PeakFlat.DiscreteClockWords Finset
attribute [local instance] PeakFlat.PeakProjectionClock.completeSubmodule

variable {I V : Type*} [Fintype I] [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem profile_step (T : PeakSystem I V) (x z : V) (u : ℂ) (v : I → ℂ)
    {A E : ℝ}
    (hA : ∀ i, ‖T.F (T.L i x+T.L i z)-(T.θ:ℂ)*v i*T.F (T.L i z)‖ ≤ A)
    (hE : ∀ i, ‖T.c i x*v i-u‖ ≤ E) :
    ‖T.F (x+z)-(T.θ:ℂ)*u*T.F z‖ ≤ A + T.θ*E := by
  rw [← T.eqn (x+z),← T.eqn z,mul_sum,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i, T.p i*(A+T.θ*E) := by
      refine sum_le_sum (fun i _ => ?_)
      rw [T.char_add,map_add]
      let y := T.L i x
      let w := T.L i z
      have he : (T.p i:ℂ)*(T.c i x*T.c i z*T.F (y+w))-
          (T.θ:ℂ)*u*((T.p i:ℂ)*(T.c i z*T.F w)) =
          (T.p i:ℂ)*T.c i z*
            (T.c i x*(T.F (y+w)-(T.θ:ℂ)*v i*T.F w) +
              (T.θ:ℂ)*((T.c i x*v i-u)*T.F w)) := by ring
      rw [he,norm_mul,norm_mul,T.char_unit,mul_one,Complex.norm_real,
        Real.norm_of_nonneg (T.p_pos _).le]
      apply mul_le_mul_of_nonneg_left _ (T.p_pos i).le
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,norm_mul,norm_mul,T.char_unit,one_mul,Complex.norm_real,
        Real.norm_of_nonneg T.θ_pos.le]
      exact add_le_add (hA i) (mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_right (norm_nonneg _) (T.bounded _)).trans (hE i)) T.θ_pos.le)
    _ = _ := by rw [← sum_mul,T.mass,one_mul]

theorem profile_base (T : PeakSystem I V) {C : ℝ}
    (h : ∀ x z, ‖T.correlation x z‖ ≤ C*‖z‖)
    (x z : V) (u : ℂ) {A : ℝ} (hA : ‖T.F x-(T.θ:ℂ)*u‖ ≤ A) :
    ‖T.F (x+z)-(T.θ:ℂ)*u*T.F z‖ ≤ C*‖z‖+A := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (T.F x*T.F z) _).trans ?_
  rw [← sub_mul,norm_mul]
  exact add_le_add (h x z) ((mul_le_of_le_one_right (norm_nonneg _) (T.bounded _)).trans hA)

namespace Presentation
variable {G W : Type*} [Group G] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] {T : PeakSystem I W} (P : Presentation T G)

theorem scale_of_time {g h : G} (ht : P.C.time g=P.C.time h) : P.S.scale g=P.S.scale h :=
  le_antisymm (P.antitone _ _ ht.ge) (P.antitone _ _ ht.le)

theorem letter_ratio (i : I) : T.r i=P.S.scale P.step^P.duration i := by
  rw [← P.gen_scale,← map_pow]
  exact P.scale_of_time ((P.duration_eq i).trans (P.time_step _).symm)

variable [Fintype (K P.C.time)] {v : peakSpace T} {i₀ : I}
  (H : Gauge P.duration P.rot (P.value v) (P.edge v) T.θ i₀)

def profileError (n : ℕ) (k : K P.C.time) (z : W) :=
  ‖T.F ((P.freq v n k:W)+z)-(T.θ:ℂ)*H.u n k*T.F z‖

theorem propagate (n : ℕ) (k : K P.C.time) (z : W) (hn : 0<n)
    (hd : ∀ i, P.duration i ≤ n) {A : ℝ}
    (hA : ∀ i, P.profileError H (n-P.duration i) (P.rot i k) (T.L i z) ≤ A) :
    P.profileError H n k z ≤ A+T.θ*(H.C*H.q^(n-1)) := by
  apply profile_step T _ _ _ (fun i => H.u ((n:ℤ)-P.duration i) (P.rot i k))
  · intro i
    rw [P.shift,← Nat.cast_sub (hd i)]
    exact hA i
  · intro i
    have h := H.edge (n-1) k i
    rw [show ((n-1:ℕ):ℤ)+1=n by omega] at h
    exact h

end Presentation
end PeakLink
