module

public import PricePlane.Layout

/-!
# Limits in their required order

A fixed finite layout is held constant. The radius A is chosen before
the copy multiplicity r, so the exterior operations never take a detour.
The asymptotic charge per copy is at most 3/2 times the output expense.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane

open Real Filter Topology

theorem log_small {x : ℝ} (hx : 1 ≤ x) :
    log (x+1) / x ≤ 3 / √x := by
  have hp : 0 < x := by linarith
  have hs : 1 ≤ √x := by simpa using sqrt_le_sqrt hx
  have hv : log (x+1) ≤ 3 * √x := by
    apply (log_le_log (by positivity) (by linarith : x+1 ≤ 2*x)).trans
    rw [log_mul (by norm_num) hp.ne']
    linarith [log_le_sub_one_of_pos (sqrt_pos.mpr hp),log_sqrt hp.le,
      log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
  rw [div_le_div_iff₀ hp (sqrt_pos.mpr hp)]
  exact (mul_le_mul_of_nonneg_right hv (sqrt_nonneg x)).trans_eq
    (by rw [mul_assoc,← sq,sq_sqrt hp.le])

theorem powers_tendsto {q : ℕ} (hq : 0 < q) :
    Tendsto (fun r : ℕ => ((q * r : ℕ) : ℝ)) atTop atTop := by
  simp only [Nat.cast_mul]
  exact Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop

theorem deficit_tendsto {q : ℕ} (hq : 0 < q) :
    Tendsto (fun r : ℕ =>
      deficit q (q*r) (typeSize (Fin q) r) / ((q*r : ℕ) : ℝ)) atTop (𝓝 0) := by
  let _ : NeZero q := ⟨hq.ne'⟩
  have hh (r : ℕ) (hr : 0 < r) :
      0 ≤ deficit q (q*r) (typeSize (Fin q) r) ∧
        deficit q (q*r) (typeSize (Fin q) r) ≤ q * log (((q*r : ℕ) : ℝ)+1) := by
    simpa only [Fintype.card_fin] using typeSize_bounds (Fin q) hr
  have hs := tendsto_sqrt_atTop.comp (powers_tendsto hq)
  have hu : Tendsto (fun r : ℕ => (q : ℝ) * (3 / √((q*r : ℕ) : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (q : ℝ))).mul
      ((tendsto_const_nhds (x := (3 : ℝ))).div_atTop hs)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x := 0)) hu
  · filter_upwards [eventually_gt_atTop 0] with r hr
    exact div_nonneg (hh r hr).1 (by positivity)
  · filter_upwards [eventually_gt_atTop 0] with r hr
    have hp : 1 ≤ ((q*r : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hq hr
    exact (div_le_div_of_nonneg_right (hh r hr).2 (by positivity)).trans (by
      rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (log_small hp) (by positivity))

namespace Layout
variable {Z : Type*} {m : ℕ} [Fintype Z] (L : Layout Z m)

def load (A lam : ℝ) (r : ℕ) :=
  L.net A lam (L.records*r) (typeSize (Fin L.records) r) / ((L.records*r : ℕ) : ℝ)

def detour (A : ℝ) := (L.spread + L.vertical*log L.records)/A

theorem fixed_radius {A : ℝ} (hA : 0 < A) (hs : ∀ j, |(L.z j).1| ≤ A/2)
    (ht : ∀ i, |(L.t i).1| ≤ (i.val+2)*A) (lam : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ r : ℕ in atTop, L.load A lam r ≤ (3/2)*lam*L.output + L.detour A + ε := by
  have h := ((tendsto_const_nhds (x := 2*A+lam/2)).mul (deficit_tendsto L.records_pos)).add
    ((tendsto_const_nhds (x := A*setup m)).div_atTop (powers_tendsto L.records_pos))
  rw [mul_zero,zero_add] at h
  filter_upwards [eventually_gt_atTop 0,h.eventually_lt_const he] with r hr hx
  let _ : NeZero L.records := ⟨L.records_pos.ne'⟩
  have hh : 0 ≤ deficit L.records (L.records*r) (typeSize (Fin L.records) r) := by
    simpa only [Fintype.card_fin] using (typeSize_bounds (Fin L.records) hr).1
  have hp : 0 < ((L.records*r : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos L.records_pos hr
  apply (div_le_div_of_nonneg_right (L.net_le hA hs ht lam _ _ hh) hp.le).trans
  rw [add_div,add_div,mul_div_cancel_left₀ _ hp.ne',mul_div_assoc,add_assoc]
  exact add_le_add le_rfl hx.le

theorem asymptotic (lam : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ A : ℝ in atTop, 0 < A ∧ (∀ j, |(L.z j).1| ≤ A/2) ∧
      (∀ i, |(L.t i).1| ≤ (i.val+2)*A) ∧
      ∀ᶠ r : ℕ in atTop, L.load A lam r ≤ (3/2)*lam*L.output + ε := by
  have h1 : ∀ᶠ A : ℝ in atTop, ∀ j, |(L.z j).1| ≤ A/2 := by
    apply eventually_all.mpr
    intro j
    filter_upwards [eventually_ge_atTop (2*|(L.z j).1|)] with A hA
    linarith
  have h2 : ∀ᶠ A : ℝ in atTop, ∀ i, |(L.t i).1| ≤ (i.val+2)*A := by
    apply eventually_all.mpr
    intro i
    filter_upwards [eventually_ge_atTop |(L.t i).1|] with A hA
    have h0 := (abs_nonneg _).trans hA
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) i.val) h0]
  have h3 : Tendsto L.detour atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_gt_atTop 0,h1,h2,h3.eventually_lt_const (half_pos he)]
    with A hA hs ht hd
  refine ⟨hA,hs,ht,?_⟩
  filter_upwards [L.fixed_radius hA hs ht lam (half_pos he)] with r hr
  linarith

end Layout
end PhasePrices.Plane
