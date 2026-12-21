import PinnedProfiles.Binary

/-! A spatial parent admits a variable-rank microscopic cover for each offset. -/

noncomputable section
open Finset SpreadProjections
open scoped Classical

namespace PinnedProfiles


variable {I : Type*}

/-- Every offset has a cover chain of length c = C₀−5. Initial and final
costs allow C·τ⁻ᵈ and C·τ⁻⁶ᵈ with C=2^κ, τ=2^(-m). -/
def Micro (S : Finset I) (c m : ℕ) (d κ : ℝ) (w : ℕ → ℕ → ℝ) : Prop :=
  ∀ h < m, ∃ A : ℕ → I → Finset I,
    Covered S S (A 0) (two (κ+d*m)) ∧
    (∀ o < c, ∀ i ∈ S, Covered S (A o i) (A (o+1))
      (two (κ + (d-w o h)*m))) ∧
    ∀ i ∈ S, ((A c i).card : ℝ) ≤ two (κ+6*d*m)

theorem micro_bound {S : Finset I} {c m : ℕ} {d κ : ℝ} {w : ℕ → ℕ → ℝ}
    (hm : 0 < m) (hcov : Micro S c m d κ w) :
    (S.card : ℝ) ≤ two (logCap c m d κ w) := by
  obtain ⟨h,hh,hsel⟩ := select_offset c m hm w
  obtain ⟨A,hroot,hstep,ht⟩ := hcov h hh
  have hcap := cover_card S A (fun o => two (κ + (d-w o h)*m)) (two_pos _).le
    (fun _ _ => (two_pos _).le) hroot hstep ht
  apply hcap.trans
  rw [product_two _ (fun o => κ + (d-w o h)*m), ← two_add, ← two_add]
  apply two_mono
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_mul, sum_sub_distrib,
    sum_const,card_range,nsmul_eq_mul]
  change credit c m w ≤ _ at hsel
  unfold logCap width overhead
  push_cast
  linarith only [hsel]

/-- Concrete radii a=Sⱼ·2^(−om−h). -/
def radius (S : ℝ) (m o h : ℕ) : ℝ := S / two ((o:ℝ)*m+h)

theorem radius_next (S : ℝ) (m o h : ℕ) :
    radius S m (o+1) h = radius S m o h / two m := by
  unfold radius
  rw [div_div, ← two_add]
  push_cast
  congr 2
  ring

theorem initial_radius {S : ℝ} (hS : 0 ≤ S) {m h : ℕ} (hh : h < m) :
    S / two m ≤ radius S m 0 h := by
  simp only [radius,Nat.cast_zero,zero_mul,zero_add]
  exact div_le_div_of_nonneg_left hS (two_pos _) (two_mono (by exact_mod_cast hh.le))

theorem last_radius {S : ℝ} (hS : 0 ≤ S) (c m h : ℕ) :
    radius S m c h ≤ two (5*m) * (S / two (width c m)) := by
  have h : two (width c m) = two ((c:ℝ)*m)*two (5*m) := by
    rw [← two_add,width]
    push_cast
    congr 1
    ring
  apply le_trans (b := S / two ((c:ℝ)*m))
  · apply div_le_div_of_nonneg_left hS (two_pos _)
    exact two_mono (le_add_of_nonneg_right (by positivity))
  · rw [h]
    rw [← div_div, mul_div_cancel₀ _ (two_pos _).ne']

theorem micro_ball_bound {X : Type*} [PseudoMetricSpace X] {S : Finset I}
    (z : I → X) (a : ℝ) {c m : ℕ} {d κ : ℝ} {w : ℕ → ℕ → ℝ}
    (hm : 0 < m)
    (hr : ∀ h < m, Covered S S (localBall S z (radius a m 0 h)) (two (κ+d*m)))
    (hs : ∀ h < m, ∀ o < c, ∀ i ∈ S,
      Covered S (localBall S z (radius a m o h) i)
        (localBall S z (radius a m (o+1) h)) (two (κ+(d-w o h)*m)))
    (ht : ∀ h < m, ∀ i ∈ S, ((localBall S z (radius a m c h) i).card : ℝ) ≤ two (κ+6*d*m)) :
    (S.card : ℝ) ≤ two (logCap c m d κ w) :=
  micro_bound hm (fun h hh => ⟨fun o => localBall S z (radius a m o h),hr h hh,
    hs h hh,ht h hh⟩)

end PinnedProfiles
