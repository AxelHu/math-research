import PeakCoeff.Digits.RationalOrbit

/-! An extremal orbit in every fundamental shell has representative
+1 or -1. This classification holds for biased digits as well. -/

noncomputable section
namespace PeakDigits
open MeasureTheory PeakFlat.ActualFourierLaw Filter Topology

def OnOrbit (s : ℕ) (v : ℝ) : Prop :=
  ∃ n m : ℕ,(s:ℝ)^n*|v|=(s:ℝ)^m

theorem unique_scale {s : ℕ} {x : ℝ} (hs : 1<(s:ℝ)) (h : OnOrbit s x)
    (hl : 1/(s:ℝ)< |x|) (hu : |x|<(s:ℝ)) : |x|=1 := by
  obtain ⟨n,m,he⟩ := h
  have hp := zero_lt_one.trans hs
  have h1 : m<n+1 := (pow_lt_pow_iff_right₀ hs).1 (by
    rw [pow_succ,←he]
    exact mul_lt_mul_of_pos_left hu (by positivity))
  have h2 : n<m+1 := (pow_lt_pow_iff_right₀ hs).1 (by
    rw [pow_succ,←he,mul_assoc]
    exact lt_mul_of_one_lt_right (by positivity) ((div_lt_iff₀ hp).1 hl))
  rw [show m=n by omega] at he
  exact (mul_right_eq_self₀.mp he).resolve_right (by positivity)

namespace Law
variable {s : ℕ} {p : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] (H : Law s p ν)
include H

theorem powers_on_orbit {x : ℝ} (h : OnOrbit s x) :
    ∀ᶠ n : ℕ in atTop, ‖fourier ν ((s:ℝ)^n*x)‖=‖fourier ν 1‖ := by
  obtain ⟨N,m,he⟩ := h
  filter_upwards [eventually_ge_atTop N] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [←modulus_abs,abs_mul,abs_of_nonneg (by positivity : 0≤(s:ℝ)^(N+k)),
    Nat.add_comm,pow_add,mul_assoc,he,←pow_add,H.at_powers]

theorem orbit_iff {x : ℝ} (hx : x≠0) :
    (∀ n : ℕ, ‖fourier ν 1‖≤‖fourier ν ((s:ℝ)^n*x)‖) ↔ OnOrbit s x := by
  constructor
  · intro h
    obtain ⟨n,k,hk⟩ := H.rational_orbit H.height_pos h
    have hs := H.pos
    have hne : k.natAbs≠0 := by
      intro he
      have hh : k=0 := Int.natAbs_eq_zero.1 he
      exact (mul_ne_zero (pow_ne_zero n hs.ne') hx) (hk.trans (by simp [hh]))
    have he : (k.natAbs:ℝ)=(s:ℝ)^n*|x| := by
      rw [Nat.cast_natAbs,Int.cast_abs,←hk,abs_mul,abs_of_nonneg (by positivity : 0≤(s:ℝ)^n)]
    have hh : ‖fourier ν 1‖≤‖fourier ν (k.natAbs:ℝ)‖ := by
      rw [Nat.cast_natAbs,Int.cast_abs,←hk,modulus_abs]
      exact h n
    obtain ⟨m,hm⟩ := (H.integer_maximizers hne).1 hh
    exact ⟨n,m,by rw [←he,hm,Nat.cast_pow]⟩
  · intro h n
    obtain ⟨m,hf,hm⟩ := ((H.powers_on_orbit h).and (eventually_ge_atTop n)).exists
    exact hf.ge.trans (H.antitone_orbit x hm)

theorem shell {v : ℝ} (hl : 1/(s:ℝ)< |v|) (hu : |v|<(s:ℝ)) :
    (∀ n : ℕ, ‖fourier ν 1‖≤‖fourier ν ((s:ℝ)^n*v)‖) ↔ v=1 ∨ v= -1 := by
  have hs := H.pos
  rw [H.orbit_iff (abs_pos.mp ((by positivity : 0<1/(s:ℝ)).trans hl))]
  constructor
  · intro h
    exact (abs_eq (by norm_num : (0:ℝ)≤1)).1 (unique_scale H.large h hl hu)
  · intro h
    exact ⟨0,0,by simp only [pow_zero,one_mul,(abs_eq (by norm_num : (0:ℝ)≤1)).2 h]⟩

theorem shell_pos {v a : ℝ} (ha : 1/(s:ℝ)<a) (ha' : a<1)
    (hv : v ∈ Set.Icc a ((s:ℝ)*a)) :
    (∀ n : ℕ, ‖fourier ν 1‖≤‖fourier ν ((s:ℝ)^n*v)‖) ↔ v=1 := by
  have hs := H.pos
  have hp : 0<v := (by positivity : 0<1/(s:ℝ)).trans (ha.trans_le hv.1)
  have hu := hv.2.trans_lt (mul_lt_of_lt_one_right hs ha')
  rw [H.shell (by rw [abs_of_pos hp]; exact ha.trans_le hv.1)
    (by rw [abs_of_pos hp]; exact hu), or_iff_left (by linarith)]

end Law
end PeakDigits
