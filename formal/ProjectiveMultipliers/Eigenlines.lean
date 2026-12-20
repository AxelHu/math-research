import ProjectiveMultipliers.MatrixTests
import Mathlib.Tactic.FieldSimp

/-! A trace-and-direction test rules out a common eigenline. The key
identity interpolates an arbitrary binary quadratic on three directions,
including the point at infinity and without extracting roots. -/

noncomputable section

namespace ProjectiveMultipliers

open Matrix
open scoped ComplexConjugate

theorem vec_ne {v : Vec} (hv : v ≠ 0) : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
  by_contra! h
  exact hv (funext (Fin.forall_fin_two.mpr h))

theorem image_ne (R : Lift) {v : Vec} (hv : v ≠ 0) : mat R *ᵥ v ≠ 0 := by
  intro hz
  have h := congrArg (fun z => mat R⁻¹ *ᵥ z) hz
  simp only [mat, Matrix.mulVec_mulVec, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
    SpecialLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_zero] at h
  exact hv h

theorem parallel {v w : Vec} (hv : v ≠ 0) (hw : w ≠ 0) (h : wedge v w = 0) :
    ∃ a : ℂ, a ≠ 0 ∧ v = a • w := by
  have h' : ∃ a : ℂ, v = a • w := by
    unfold wedge at h
    rcases vec_ne hw with h₀ | h₁
    · refine ⟨v 0 / w 0, funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
      · exact (div_mul_cancel₀ _ h₀).symm
      · change v 1 = v 0 / w 0 * w 1
        field_simp
        linear_combination -h
    · refine ⟨v 1 / w 1, funext (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)⟩
      · change v 0 = v 1 / w 1 * w 0
        field_simp
        linear_combination h
      · exact (div_mul_cancel₀ _ h₁).symm
  obtain ⟨a, ha⟩ := h'
  refine ⟨a, ?_, ha⟩
  intro h₀
  rw [h₀, zero_smul] at ha
  exact hv ha

theorem parallel_moves {v w : Vec} (R : Lift)
    (hv : v ≠ 0) (hw : w ≠ 0) (h : wedge v w = 0) (hr : moves R v = 0) :
    moves R w = 0 := by
  obtain ⟨a, ha, rfl⟩ := parallel hv hw h
  have he : moves R (a • w) = a^2 * moves R w := by
    simp only [moves, wedge, mulVec_smul, Pi.smul_apply, smul_eq_mul]
    ring
  rw [he] at hr
  exact (mul_eq_zero.mp hr).resolve_left (pow_ne_zero 2 ha)

/-- Two different projective transformations are distinguished by their
action on at least one line. -/
def distinct (X Y : Lift) : Prop := ∃ p : Vec, moves (X * Y⁻¹) p ≠ 0

def noCommonLine (X Y : Lift) : Prop :=
  ∀ p : Vec, p ≠ 0 → moves X p ≠ 0 ∨ moves Y p ≠ 0

private theorem quadratic_identity (R : Lift) (p u v w : Vec) :
    moves R p * (wedge u v * wedge u w * wedge v w) =
      moves R u * (wedge p v * wedge p w * wedge v w) -
      moves R v * (wedge p u * wedge p w * wedge u w) +
      moves R w * (wedge p u * wedge p v * wedge u v) := by
  simp only [moves, wedge, mulVec, dotProduct, Fin.sum_univ_two]
  ring

theorem two_lines (R : Lift) (h : ∃ p, moves R p ≠ 0) :
    ∃ u v : Vec, u ≠ 0 ∧ v ≠ 0 ∧ ∀ w : Vec, w ≠ 0 → moves R w = 0 →
      wedge w u = 0 ∨ wedge w v = 0 := by
  obtain ⟨p, hp⟩ := h
  have hp0 : p ≠ 0 := by
    intro h₀
    simp [h₀, moves, wedge] at hp
  by_cases h₁ : ∃ u : Vec, u ≠ 0 ∧ moves R u = 0
  · obtain ⟨u, hu, hu'⟩ := h₁
    by_cases h₂ : ∃ v : Vec, v ≠ 0 ∧ moves R v = 0 ∧ wedge v u ≠ 0
    · obtain ⟨v, hv, hv', hvu⟩ := h₂
      refine ⟨u, v, hu, hv, ?_⟩
      intro w _ hw'
      by_contra! hn
      have he := quadratic_identity R p w v u
      rw [hw', hv', hu', zero_mul, zero_mul, zero_mul, sub_zero, add_zero] at he
      exact mul_ne_zero hp (mul_ne_zero (mul_ne_zero hn.2 hn.1) hvu) he
    · refine ⟨u,u,hu,hu,?_⟩
      intro w hw hw'
      exact Or.inl (by_contra fun hn => h₂ ⟨w,hw,hw',hn⟩)
  · exact ⟨p,p,hp0,hp0,fun w hw hw' => False.elim (h₁ ⟨w,hw,hw'⟩)⟩

theorem common_ratio {X Y : Lift} {v : Vec} (hv : v ≠ 0)
    (hx : moves X v = 0) (hy : moves Y v = 0) : moves (X * Y⁻¹) v = 0 := by
  obtain ⟨a, ha, he⟩ := parallel (image_ne Y hv) hv hy
  have h : a • (mat (X * Y⁻¹) *ᵥ v) = mat X *ᵥ v := by
    rw [← mulVec_smul, ← he, mulVec_mulVec]
    simp only [mat, ← SpecialLinearGroup.coe_mul, inv_mul_cancel_right]
  apply (mul_eq_zero.mp _).resolve_left ha
  calc
    a * moves (X * Y⁻¹) v = wedge (a • (mat (X * Y⁻¹) *ᵥ v)) v := by
      simp only [moves, wedge, Pi.smul_apply, smul_eq_mul]
      ring
    _ = 0 := by rw [h]; exact hx

/-- Two directions can be fixed before the connector is chosen. -/
theorem test_suffices {X Y : Lift} (hd : distinct X Y) :
    ∃ u v : Vec, u ≠ 0 ∧ v ≠ 0 ∧ ∀ g : Lift, probe X u v g ≠ 0 →
      traceSq (X*g) ≠ conj (traceSq (X*g)) ∧ noCommonLine (X*g) (Y*g) := by
  obtain ⟨u, v, hu, hv, h⟩ := two_lines _ hd
  refine ⟨u, v, hu, hv, ?_⟩
  intro g hg
  unfold probe at hg
  obtain ⟨ht, hboth⟩ := mul_ne_zero_iff.mp hg
  obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hboth
  refine ⟨sub_ne_zero.mp ht, ?_⟩
  intro w hw
  by_contra! hn
  have hr := common_ratio hw hn.1 hn.2
  rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right] at hr
  rcases h w hw hr with hw₁ | hw₂
  · exact h₁ (parallel_moves _ hw hu hw₁ hn.1)
  · exact h₂ (parallel_moves _ hw hv hw₂ hn.1)

end ProjectiveMultipliers
