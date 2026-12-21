import KleinCorrelations.Witness
import KleinCorrelations.Integral

/-!
# Equatorial comparison without an ordered lift

Any odd integral dependence forces an angular cost for phase
strategies. This part makes no assumption on word cancellation.
-/

noncomputable section

open Real

namespace KleinCorrelations

variable {X J Q : Type*} [Fintype X] [Fintype J] [DecidableEq Q]
variable {L : J → X → Q} {r : X → ℤ}

lemma Balanced.angles (h : Balanced L r) (θ : J → Q → ℝ) :
    ∑ x, (r x : ℝ) * (∑ j, θ j (L j x)) = 0 := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hm : ∀ x ∈ (Finset.univ : Finset X), L j x ∈ Finset.univ.image (L j) :=
    fun x hx => Finset.mem_image_of_mem _ hx
  rw [← Finset.sum_fiberwise_of_maps_to hm]
  refine Finset.sum_eq_zero fun q _ => ?_
  calc
    _ = ∑ x ∈ Finset.univ.filter (fun x => L j x = q), (r x : ℝ) * θ j q :=
      Finset.sum_congr rfl fun x hx => by rw [(Finset.mem_filter.mp hx).2]
    _ = 0 := by rw [← Finset.sum_mul, ← Int.cast_sum, h j q, Int.cast_zero, zero_mul]

private lemma angular_residue (a : ℝ) (b : ℤ) :
    ∃ k : ℤ, |a + (b : ℝ) * π - (k : ℝ) * (2 * π)| ≤ π ∧
      cos |a + (b : ℝ) * π - (k : ℝ) * (2 * π)| = (-1 : ℝ) ^ b * cos a := by
  obtain ⟨k, hk⟩ := (existsUnique_sub_zsmul_mem_Ico
    (show 0 < 2 * π by positivity) (a + (b : ℝ) * π) (-π)).exists
  rw [zsmul_eq_mul, Set.mem_Ico] at hk
  refine ⟨k, abs_le.mpr ⟨hk.1, by linarith [hk.2]⟩, ?_⟩
  rw [cos_abs, cos_sub_int_mul_two_pi, cos_add, cos_int_mul_pi, sin_int_mul_pi]
  ring

private lemma budget_bound (b : X → ℤ) (hr : Balanced L r)
    (ho : Odd (∑ x, r x * b x)) (θ : J → Q → ℝ) (k : X → ℤ) :
    π ≤ budget (fun x => (r x).natAbs)
      (fun x => |∑ j, θ j (L j x) + (b x : ℝ) * π - (k x : ℝ) * (2 * π)|) := by
  let a := fun x => (∑ j, θ j (L j x)) + (b x : ℝ) * π - (k x : ℝ) * (2 * π)
  let n := (∑ x, r x * b x) - 2 * (∑ x, r x * k x)
  have hn : n ≠ 0 := by
    obtain ⟨t, ht⟩ := ho
    unfold n
    omega
  have hn' : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have he : ∑ x, (r x : ℝ) * a x = (n : ℝ) * π := by
    unfold a n
    push_cast
    simp_rw [mul_sub, mul_add, ← mul_assoc _ _ π, ← mul_assoc _ _ (2 : ℝ)]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hr.angles θ, ← Finset.sum_mul,
        ← Finset.sum_mul, ← Finset.sum_mul]
    ring
  calc
    π ≤ |(n : ℝ)| * π := le_mul_of_one_le_left pi_pos.le hn'
    _ = |∑ x, (r x : ℝ) * a x| := by rw [he, abs_mul, abs_of_pos pi_pos]
    _ ≤ ∑ x, |(r x : ℝ) * a x| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := by simp only [budget, abs_mul, Nat.cast_natAbs, Int.cast_abs, a]

theorem phase_lower (b : X → ℤ) (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hr : Balanced L r) (ho : Odd (∑ x, r x * b x)) (θ : J → Q → ℝ) :
    ∃ d ∈ admissible (fun x => (r x).natAbs), cost μ d ≤ phaseLoss L b μ θ := by
  choose k hk using fun x => angular_residue (∑ j, θ j (L j x)) (b x)
  obtain ⟨d, hd, hle⟩ := shrink _ _ (budget_bound b hr ho θ k)
    (fun x => ⟨abs_nonneg _, (hk x).1⟩)
  refine ⟨d, hd, Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hμ x)⟩
  refine (hle x).trans_eq ?_
  rw [penalty_eq, (hk x).2]

theorem phase_bound (b : X → ℤ) (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hr : Balanced L r) (ho : Odd (∑ x, r x * b x)) (θ : J → Q → ℝ)
    (β : ℝ) (hβ : ∀ x, r x ≠ 0 → β ≤ μ x) :
    β * sin (π / (2 * (total (fun x => (r x).natAbs) : ℝ))) ^ 2 ≤ phaseLoss L b μ θ := by
  obtain ⟨d, hd, hle⟩ := phase_lower b μ hμ hr ho θ
  have h := (atom_bound μ hμ _ _ hd β (fun x hx => hβ x (Int.natAbs_pos.mp hx))).trans hle
  rwa [penalty, div_div, mul_comm _ (2 : ℝ)] at h

/-- This equality of minima does not require a lift. -/
theorem phase_exact [DecidableEq J] (b : X → ℤ) (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    (hr : IntegralLine L r) (ho : Odd (∑ x, r x * b x)) :
    ∃ v : ℝ, IsLeast (cost μ '' admissible (fun x => (r x).natAbs)) v ∧
      IsLeast (Set.range (phaseLoss L b μ)) v := by
  obtain ⟨d, hd, hm, θ, he⟩ := phase_minimum L b r μ hr.toKernelLine ho
  refine ⟨cost μ d, ⟨⟨d, hd, rfl⟩, ?_⟩, ⟨θ, he⟩, ?_⟩
  · rintro _ ⟨e, he', rfl⟩
    exact hm he'
  · rintro _ ⟨φ, rfl⟩
    obtain ⟨e, he', hle⟩ := phase_lower b μ hμ hr.balanced ho φ
    exact (hm he').trans hle

end KleinCorrelations
