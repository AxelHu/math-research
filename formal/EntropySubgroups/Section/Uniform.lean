import EntropySubgroups.Section.Bridge
import EntropySubgroups.Section.Step
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Uniform subgroups and exact interpolation

Mix the two subgroup laws inside a section, keeping translation invariance
under the smaller subgroup. Entropy is continuous even at a zero of the
mixture. No monotonicity of entropy along the segment is needed.
-/

noncomputable section

open Finset Real

namespace EntropySubgroups.Section

variable {G : Type*} [AddCommGroup G]

open Classical in
/-- The uniform subgroup law, extended by zero to the ambient group. -/
def uniform (U : AddSubgroup G) (z : G) : ℝ :=
  if z ∈ U then (Nat.card U : ℝ)⁻¹ else 0

theorem uniform_apply (U : AddSubgroup G) {z : G} (hz : z ∈ U) :
    uniform U z = (Nat.card U : ℝ)⁻¹ := if_pos hz

theorem uniform_outside (U : AddSubgroup G) {z : G} (hz : z ∉ U) :
    uniform U z = 0 := if_neg hz

theorem uniform_shift {U W : AddSubgroup G} (h : U ≤ W) (z y : G) (hy : y ∈ U) :
    uniform W (z - y) = uniform W z := by
  by_cases hz : z ∈ W
  · rw [uniform_apply W (W.sub_mem hz (h hy)), uniform_apply W hz]
  · have h' : z - y ∉ W := fun hzy => hz (by simpa using W.add_mem hzy (h hy))
    rw [uniform_outside W h', uniform_outside W hz]

variable [Fintype G]

/-- A sum over the subgroup can replace a zero extension. -/
theorem sum_inside (U : AddSubgroup G) [Fintype U] (f : G → ℝ)
    (h : ∀ z, z ∉ U → f z = 0) : ∑ z, f z = ∑ z : U, f z := by
  symm
  exact Fintype.sum_of_injective U.subtype U.subtype_injective _ _
    (fun z hz => h z (fun hmem => hz ⟨⟨z, hmem⟩, rfl⟩)) (fun _ => rfl)

theorem uniform_law (U : AddSubgroup G) : IsLaw (uniform U) := by
  classical
  refine ⟨?_, ?_⟩
  · intro z
    by_cases hz : z ∈ U
    · rw [uniform_apply U hz]
      positivity
    · exact (uniform_outside U hz).ge
  · rw [sum_inside U _ (fun _ => uniform_outside U)]
    have hpos : (0 : ℝ) < Nat.card U := by exact_mod_cast Nat.card_pos
    simp only [uniform_apply U (Subtype.property _), sum_const, card_univ, nsmul_eq_mul,
      ← Nat.card_eq_fintype_card, mul_inv_cancel₀ hpos.ne']

theorem H_uniform (U : AddSubgroup G) : H (uniform U) = log (Nat.card U) := by
  calc
    _ = ∑ z, uniform U z * log (Nat.card U) := by
      refine sum_congr rfl fun z _ => ?_
      by_cases hz : z ∈ U
      · rw [uniform_apply U hz, log_inv, neg_neg]
      · rw [uniform_outside U hz, zero_mul, zero_mul]
    _ = _ := by rw [← sum_mul, (uniform_law U).2, one_mul]

theorem conv_comm (w v : G → ℝ) : conv w v = conv v w := by
  funext z
  refine Fintype.sum_equiv (Equiv.subLeft z) _ _ fun x => ?_
  rw [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

theorem conv_uniform (U : AddSubgroup G) (w : G → ℝ)
    (hinv : ∀ z y, y ∈ U → w (z - y) = w z) : conv w (uniform U) = w := by
  rw [conv_comm]
  funext z
  calc
    _ = ∑ x, uniform U x * w z := by
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ U
      · rw [hinv z x hx]
      · rw [uniform_outside U hx, zero_mul, zero_mul]
    _ = _ := by rw [← sum_mul, (uniform_law U).2, one_mul]

theorem uniform_pair (W : AddSubgroup G) :
    ∃ X Y : G → ℝ, IsLaw X ∧ IsLaw Y ∧ H X = log (Nat.card W) ∧
      H Y = log (Nat.card W) ∧ Hsum X Y = log (Nat.card W) := by
  refine ⟨uniform W, uniform W, uniform_law W, uniform_law W, H_uniform W, H_uniform W, ?_⟩
  rw [Hsum, conv_uniform W _ (uniform_shift le_rfl), H_uniform]

/-- The zero-entropy case does not require a nontrivial prime section. -/
theorem zero_pair (G : Type*) [AddCommGroup G] [Fintype G] :
    ∃ X Y : G → ℝ, IsLaw X ∧ IsLaw Y ∧ H X = 0 ∧ H Y = 0 ∧ Hsum X Y = 0 := by
  simpa only [AddSubgroup.card_bot, Nat.cast_one, log_one] using uniform_pair (⊥ : AddSubgroup G)

namespace Step

variable (S : Step G)

private def blend (t : ℝ) (z : G) : ℝ :=
  (1 - t) * uniform S.U z + t * uniform S.W z

private theorem blend_law {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    IsLaw (S.blend t) := by
  have hu := uniform_law S.U
  have hw := uniform_law S.W
  constructor
  · exact fun z => add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hu.1 z))
      (mul_nonneg ht.1 (hw.1 z))
  · simp only [blend, sum_add_distrib, ← mul_sum, hu.2, hw.2, mul_one, sub_add_cancel]

private theorem blend_continuous : Continuous (fun t => H (S.blend t)) := by
  unfold H
  refine continuous_finset_sum _ fun z _ => ?_
  have hc : Continuous (fun t => S.blend t z) := by unfold blend; fun_prop
  simp only [mul_neg]
  exact (Real.continuous_mul_log.comp hc).neg

/-- The first law is supported on W and constant on each U-coset. -/
theorem below_invariant {u : ℝ} (ha : S.a ≤ u) (hb : u ≤ S.b) :
    ∃ X : G → ℝ, IsLaw X ∧ H X = u ∧ (∀ z, z ∉ S.W → X z = 0) ∧
      (∀ z y, y ∈ S.U → X (z - y) = X z) ∧ conv X (uniform S.U) = X := by
  have h0 : S.blend 0 = uniform S.U := by funext z; simp [blend]
  have h1 : S.blend 1 = uniform S.W := by funext z; simp [blend]
  have hmem : u ∈ Set.Icc (H (S.blend 0)) (H (S.blend 1)) := by
    rw [h0, h1, H_uniform, H_uniform]
    exact ⟨ha, hb⟩
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc zero_le_one S.blend_continuous.continuousOn hmem
  have hinv (z y : G) (hy : y ∈ S.U) : S.blend t (z-y) = S.blend t z := by
    unfold blend
    rw [uniform_shift (le_refl S.U) z y hy, uniform_shift S.le z y hy]
  refine ⟨S.blend t, S.blend_law ht, he, ?_, hinv, conv_uniform S.U _ hinv⟩
  intro z hz
  have hz' : z ∉ S.U := fun h => hz (S.le h)
  simp only [blend, uniform_outside S.U hz', uniform_outside S.W hz, mul_zero, add_zero]

/-- The second entropy can meet any lower bound at most the lower endpoint. -/
theorem below {u v : ℝ} (ha : S.a ≤ u) (hb : u ≤ S.b) (_hv : v ≤ S.a) :
    ∃ X Y : G → ℝ, IsLaw X ∧ IsLaw Y ∧ H X = u ∧ H Y = S.a ∧ Hsum X Y = u := by
  obtain ⟨X, hx, he, _, _, hconv⟩ := S.below_invariant ha hb
  exact ⟨X, uniform S.U, hx, uniform_law S.U, he, H_uniform S.U, by rw [Hsum, hconv, he]⟩

end Step

end EntropySubgroups.Section
