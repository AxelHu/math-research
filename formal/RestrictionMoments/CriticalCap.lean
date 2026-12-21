import RestrictionMoments.Dictionaries
import Mathlib.Data.Int.Interval

/-!
# The additional pointwise constant in Theorem 1.1

Only the upper counting asymptotic is used here. The elementary simplex
count gives this hypothesis for the positive semigroup in the paper.
The result is uniform if the same threshold works for the whole family.
-/

namespace RestrictionMoments

noncomputable section
open Finset MeasureTheory SemigroupLimits Real Filter
open scoped Topology

def CountBound (S : Set ℤ) (r : ℕ) (C : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ᶠ k : ℕ in atTop, ∀ s : Finset ℤ, (s : Set ℤ) ⊆ S →
    (∀ i ∈ s, i ≤ k) → (s.card : ℝ) ≤ (C+η) * (log k)^r

def CriticalCap {I : Type*} (μ : I → Measure Point) (r : ℕ) (A : ℝ) : Prop :=
  ∀ᶠ k : ℕ in atTop, ∀ i : I,
    ‖characterMean (μ i) k‖^2 * (log k)^r * log (log k) ≤ A^2

def potential (n : ℕ) := log (log ((max n 2 : ℕ) : ℝ))

theorem potential_mono : Monotone potential := by
  intro a b hab
  have hx : 1 < ((max a 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < max a 2)
  have hy : ((max a 2 : ℕ) : ℝ) ≤ (max b 2 : ℕ) :=
    Nat.cast_le.mpr (max_le_max hab le_rfl)
  exact log_le_log (log_pos hx) (log_le_log (by linarith) hy)

theorem lower_increment {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x-y ≤ x * (log x - log y) := by
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  have hu := mul_le_mul_of_nonneg_right h hx.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hx.ne'] at hu
  linarith

theorem critical_increment {x a M : ℝ} (hx : 2 < x) (ha : 0 ≤ a)
    (hh : a*x*log x ≤ M) :
    a ≤ M * (log (log x) - log (log (x-1))) := by
  have hx₁ := log_pos (show 1 < x by linarith)
  have hx₂ := log_pos (show 1 < x-1 by linarith)
  have h₁ := lower_increment (show 0 < x by linarith) (show 0 < x-1 by linarith)
  have h₂ := mul_le_mul_of_nonneg_left (lower_increment hx₁ hx₂) (show 0 ≤ x by linarith)
  have hd : 0 ≤ log (log x) - log (log (x-1)) := by
    apply sub_nonneg.mpr
    exact log_le_log hx₂ (log_le_log (by linarith) (by linarith))
  have hw : 1 ≤ x * (log x * (log (log x) - log (log (x-1)))) := by
    linarith
  apply (le_mul_of_one_le_right ha hw).trans
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hh hd

theorem point_cost {r : ℕ} {x k η C A a : ℝ}
    (hC : 0 < C) (hη : 0 < η) (hx : 2 < x) (hk : 1 < k)
    (hL : log (C+η) ≤ η * log (log k)) (ha : 0 ≤ a)
    (hc : x ≤ (C+η) * (log k)^r)
    (hp : a * (log k)^r * log (log k) ≤ A^2) :
    a ≤ A^2 * (C+η) * (r+η) * (log (log x) - log (log (x-1))) := by
  have hu := log_pos hk
  have hx₀ : 0 < x := by linarith
  have hv := log_le_log hx₀ hc
  rw [log_mul (by positivity) (by positivity), log_pow] at hv
  have hl : log x ≤ (r+η)*log (log k) := by linarith
  apply critical_increment hx ha
  calc
    a*x*log x ≤ a*((C+η)*(log k)^r) * ((r+η)*log (log k)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hc ha) hl
        (log_nonneg (by linarith)) (by positivity)
    _ = (a*(log k)^r*log (log k)) * (C+η) * (r+η) := by ring
    _ ≤ A^2 * (C+η) * (r+η) := by gcongr

variable {S : Set ℤ} {C A η ε ρ K : ℝ} {r D : ℕ} {I : Type*}
  (μ : I → Measure Point) [∀ i, IsProbabilityMeasure (μ i)]

theorem max_lower_bound {s : Finset ℤ} (hS : ∀ k ∈ S, 0 < k)
    (hs : (s : Set ℤ) ⊆ S) (h : s.Nonempty) :
    s.card ≤ (s.max' h).toNat := by
  have hh : s ⊆ Icc (1 : ℤ) (s.max' h) := by
    intro k hk
    have hp := hS k (hs hk)
    exact mem_Icc.mpr ⟨by omega, s.le_max' k hk⟩
  have hc := card_le_card hh
  rw [Int.card_Icc, add_sub_cancel_right] at hc
  exact hc

theorem potential_bound (hS : ∀ k ∈ S, 0 < k) (hC : 0 < C) (hη : 0 < η)
    (hg : CountBound S r C) (he : CriticalCap μ r A) :
    ∃ M : ℕ, ∀ (i : I) (s : Finset ℤ), (s : Set ℤ) ⊆ S →
      restricted (μ i) s ≤ (M : ℝ) +
        A^2 * (C+η) * (r+η) * (potential s.card - potential 0) := by
  have ht : Tendsto (fun k : ℕ => η * log (log k)) atTop atTop :=
    (tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul_atTop hη
  obtain ⟨M,hM⟩ := eventually_atTop.1
    ((eventually_gt_atTop 2).and ((ht.eventually (eventually_ge_atTop (log (C+η)))).and
      ((hg η hη).and he)))
  refine ⟨M, ?_⟩
  intro i s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    intro hs
    by_cases hm : s.card ≤ M
    · have h₀ := sub_nonneg.mpr (potential_mono (Nat.zero_le s.card))
      apply (restricted_le_card (μ i) s).trans
      exact (Nat.cast_le.mpr hm).trans (le_add_of_nonneg_right (by positivity))
    have hn : 2 < s.card := (hM s.card (le_of_not_ge hm)).1
    have h := card_pos.mp (by omega : 0 < s.card)
    let z := s.max' h
    let k := z.toNat
    have hmem : z ∈ s := max'_mem s h
    have hu : (k : ℤ) = z := Int.toNat_of_nonneg (hS z (hs hmem)).le
    have hz : s.card ≤ k := max_lower_bound hS hs h
    obtain ⟨_, hL, hc, hp⟩ := hM k (by omega)
    have h₁ := hc s hs (fun j hj => by rw [hu]; exact s.le_max' j hj)
    have hk : 1 < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
    have hn' : 2 < (s.card : ℝ) := by exact_mod_cast hn
    have h₂ := point_cost hC hη hn' hk hL (sq_nonneg _) h₁ (hp i)
    rw [hu] at h₂
    have ha : potential s.card = log (log s.card) := by
      rw [potential, max_eq_left hn.le]
    have hb : potential (s.erase z).card = log (log ((s.card : ℝ)-1)) := by
      rw [potential, card_erase_of_mem hmem, max_eq_left (by omega),
        Nat.cast_sub (by omega), Nat.cast_one]
    rw [← ha, ← hb] at h₂
    have hprev := ih (s.erase z) (erase_ssubset hmem)
      (fun _ hj => hs (mem_of_mem_erase hj))
    have hsplit : restricted (μ i) (s.erase z) + ‖characterMean (μ i) z‖^2 =
        restricted (μ i) s := sum_erase_add _ _ hmem
    linarith

theorem choose_slack (r : ℕ) (C A : ℝ) (hε : 0 < ε) :
    ∃ η > 0, A^2 * (C+η) * (r+η) < r*C*A^2 + ε/2 := by
  let f (x : ℝ) := A^2 * (C+x) * (r+x)
  have h₀ : f 0 < r*C*A^2 + ε/2 := by dsimp [f]; linarith
  have hc : Continuous f := by unfold f; fun_prop
  have hop : IsOpen {x | f x < r*C*A^2 + ε/2} := isOpen_lt hc continuous_const
  obtain ⟨d,hd,hs⟩ := Metric.isOpen_iff.mp hop 0 h₀
  refine ⟨d/2, half_pos hd, hs ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hd)]
  exact half_lt_self hd

theorem pointwise_restriction (hS : ∀ k ∈ S, 0 < k) (hC : 0 < C)
    (hg : CountBound S r C) (he : CriticalCap μ r A) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (i : I) (s : Finset ℤ), (s : Set ℤ) ⊆ S → s.card ≤ N →
      (∑ k ∈ s, ‖∫ x, (fourier k : Wave) x ∂μ i‖ ^ 2) ≤
        (r*C*A^2+ε) * log (log N) := by
  obtain ⟨η,hη,hsl⟩ := choose_slack r C A hε
  obtain ⟨M,hm⟩ := potential_bound μ hS hC hη hg he
  let b := A^2*(C+η)*(r+η)
  have hb : 0 ≤ b := by unfold b; positivity
  have hδ : 0 < r*C*A^2+ε-b := by unfold b; linarith
  have ht : Tendsto (fun k : ℕ => (r*C*A^2+ε-b) * log (log k)) atTop atTop :=
    (tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul_atTop hδ
  filter_upwards [eventually_ge_atTop 2,
    ht.eventually (eventually_ge_atTop ((M : ℝ) - b*potential 0))] with N hN hp i s hs hc
  refine (hm i s hs).trans ?_
  have hd := mul_le_mul_of_nonneg_left (potential_mono hc) hb
  have h₀ : potential N = log (log N) := by rw [potential, max_eq_left hN]
  rw [h₀] at hd
  change (M : ℝ) - b * potential 0 ≤ (r*C*A^2+ε-b) * log (log N) at hp
  change (M : ℝ) + b * (potential s.card - potential 0) ≤ _
  linarith

theorem critical_restriction (hr : 0 < ρ) (hK : 1 ≤ K) (hμ : ∀ i, Lorentz (μ i) ρ K)
    (hS : ∀ k ∈ S, 0 < k) (hD : Dictionaries S D) (hC : 0 < C)
    (hg : CountBound S r C) (he : CriticalCap μ r A) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (i : I) (s : Finset ℤ), (s : Set ℤ) ⊆ S → s.card ≤ N →
      (∑ k ∈ s, ‖∫ x, (fourier k : Wave) x ∂μ i‖ ^ 2) ≤
        (min ρ (r*C*A^2)+ε) * log (log N) := by
  rcases le_total ρ (r*C*A^2) with h|h
  · rw [min_eq_left h]
    exact quantitative_restriction μ hr hK hμ hS hD hε
  · rw [min_eq_right h]
    exact pointwise_restriction μ hS hC hg he hε

end
end RestrictionMoments
