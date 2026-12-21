import PhaseScales.SevenUpper

/-!
# Quantitative comparison of the three finite-copy orders

The two distinguishing orders below are minima of nonempty sets.
We give direct finite inequalities as well as logarithmic lower bounds.
-/

namespace PhaseScales.Seven

open PhaseDetection PhaseDetection.Glue

variable {p : ℕ} [Fact p.Prime] {t : ZMod p} {ψ : AddChar (ZMod p) ℂ}

def distinguishes {B : Type*} (t : ZMod p) (ψ : AddChar (ZMod p) ℂ) (f : ℂ → B) (k : ℕ) : Prop :=
  ∃ π τ : Fin 7 → Equiv.Perm (Fin k),
    f (moment (readout p) (twist t) π τ ψ 1) ≠ f (moment (readout p) (twist (-t)) π τ ψ 1)

noncomputable def complexOrder (t : ZMod p) (ψ : AddChar (ZMod p) ℂ) : ℕ :=
  sInf {k | distinguishes t ψ id k}

noncomputable def absoluteOrder (t : ZMod p) (ψ : AddChar (ZMod p) ℂ) : ℕ :=
  sInf {k | distinguishes t ψ (‖·‖) k}

theorem complex_minimum (hp : 5 < p) (ht : t ^ 2 = 2) (hψ : ψ.IsPrimitive) :
    distinguishes t ψ id (complexOrder t ψ) := by
  obtain ⟨k,_,hd⟩ := complex_upper hp ht hψ
  exact Nat.sInf_mem (s := {k | distinguishes t ψ id k}) ⟨k,hd⟩

theorem absolute_minimum (hp : 5 < p) (ht : t ^ 2 = 2) (hψ : ψ.IsPrimitive) :
    distinguishes t ψ (‖·‖) (absoluteOrder t ψ) := by
  obtain ⟨k,_,hd⟩ := absolute_upper hp ht hψ
  exact Nat.sInf_mem (s := {k | distinguishes t ψ (‖·‖) k}) ⟨k,hd⟩

private theorem unphased (Q R : QuadraticForm (ZMod p) (Cubic p))
    (ψ : AddChar (ZMod p) ℂ) {k : ℕ} (π τ : Fin 7 → Equiv.Perm (Fin k)) :
    moment (readout p) Q π τ ψ 0 = moment (readout p) R π τ ψ 0 := by
  simp [moment]

theorem order_chain (hp : 5 < p) (ht : t ^ 2 = 2) (hψ : ψ.IsPrimitive) :
    detectionOrder (readout p) = 3 ∧ 3 ≤ complexOrder t ψ ∧
      complexOrder t ψ ≤ absoluteOrder t ψ := by
  refine ⟨(detection hp).2.2.1, ?_, ?_⟩
  · obtain ⟨π,τ,hd⟩ := complex_minimum hp ht hψ
    by_contra! hlt
    have hk : complexOrder t ψ ≤ 2 := by omega
    apply hd
    exact ((full hp).small_moments _ ψ hk π τ).trans
      ((unphased _ _ ψ π τ).trans ((full hp).small_moments _ ψ hk π τ).symm)
  · obtain ⟨π,τ,hd⟩ := absolute_minimum hp ht hψ
    exact Nat.sInf_le (s := {k | distinguishes t ψ id k})
      ⟨π,τ,fun h => hd (congrArg (‖·‖) h)⟩

theorem complex_bounds (hp : 5 < p) (ht : t ^ 2 = 2) (hψ : ψ.IsPrimitive) :
    normRadius p ≤ 40 ^ (16 * complexOrder t ψ) ∧
      complexOrder t ψ ≤ 14 + 24 * Nat.log 2 (normRadius p + 1) := by
  obtain ⟨π,τ,hd⟩ := complex_minimum hp ht hψ
  have h := radius_bound_of_moment_ne ht (by omega) hψ π τ hd
  rw [Fintype.card_fin] at h
  obtain ⟨k,hk,hw⟩ := complex_upper hp ht hψ
  exact ⟨h,(Nat.sInf_le (s := {k | distinguishes t ψ id k}) (m := k) hw).trans hk⟩

theorem absolute_bounds (hp : 5 < p) (ht : t ^ 2 = 2) (hψ : ψ.IsPrimitive) :
    p ≤ 40 ^ (32 * absoluteOrder t ψ) ∧
      absoluteOrder t ψ ≤ 8 + 3 * Nat.log 2 ((p-1)/2) := by
  obtain ⟨π,τ,hd⟩ := absolute_minimum hp ht hψ
  have h := prime_bound_of_norm_ne ht (by omega) hψ π τ hd
  rw [Fintype.card_fin] at h
  obtain ⟨k,hk,hw⟩ := absolute_upper hp ht hψ
  exact ⟨h,(Nat.sInf_le (s := {k | distinguishes t ψ (‖·‖) k}) (m := k) hw).trans
    (hk.trans (absoluteBound_le p))⟩

private theorem small_log {a n : ℕ} (hn : 0 < n) (ha : a ≤ 40 ^ n) :
    Nat.log 2 a + 1 ≤ 6 * n := by
  have hh : a < 2 ^ (6 * n) := by
    rw [pow_mul]
    exact ha.trans_lt (Nat.pow_lt_pow_left (by decide) hn.ne')
  exact Nat.log_lt_of_lt_pow' (by omega) hh

/-- Explicit uniform constants in the two logarithmic estimates. -/
theorem logarithmic_orders (hp : 5 < p) (ht : t ^ 2 = 2) (hψ : ψ.IsPrimitive) :
    Nat.log 2 (normRadius p) + 1 ≤ 96 * complexOrder t ψ ∧
    complexOrder t ψ ≤ 38 * (Nat.log 2 (normRadius p) + 1) ∧
    Nat.log 2 p + 1 ≤ 192 * absoluteOrder t ψ ∧
    absoluteOrder t ψ ≤ 11 * Nat.log 2 p := by
  obtain ⟨_,hc,ha⟩ := order_chain hp ht hψ
  obtain ⟨hc₁,hc₂⟩ := complex_bounds hp ht hψ
  obtain ⟨ha₁,ha₂⟩ := absolute_bounds hp ht hψ
  have lc := small_log (by omega : 0 < 16 * complexOrder t ψ) hc₁
  have la := small_log (by omega : 0 < 32 * absoluteOrder t ψ) ha₁
  have hr := normRadius_pos ht (by omega)
  have hic : Nat.log 2 (normRadius p + 1) ≤ Nat.log 2 (normRadius p) + 1 := by
    have hu := Nat.lt_pow_succ_log_self Nat.one_lt_two (normRadius p)
    have hh : normRadius p + 1 < 2 ^ ((Nat.log 2 (normRadius p)).succ + 1) := by
      rw [pow_succ]
      omega
    have := Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero _) hh
    omega
  have hia := Nat.log_mono_right (b := 2) (by omega : (p-1)/2 ≤ p)
  have lp : 0 < Nat.log 2 p := Nat.log_pos_iff.mpr ⟨by omega,by decide⟩
  omega

end PhaseScales.Seven
