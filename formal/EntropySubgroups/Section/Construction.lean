import EntropySubgroups.Section.Chain
import EntropySubgroups.Section.Uniform

/-!
# Uniform lifting from a prime section

A law on the prime quotient is spread uniformly on each fibre, and
extended by zero outside the upper subgroup. This operation commutes
with convolution. Thus the same additive entropy term occurs in both
individual entropies and in the entropy of their independent sum.
-/

noncomputable section

open Finset Real

namespace EntropySubgroups.Section.Step

variable {G : Type*} [AddCommGroup G] (S : Step G)

open Classical in
/-- Every point over a quotient atom receives an equal share of that atom. -/
def lift (x : ZMod S.p → ℝ) (z : G) : ℝ :=
  if hz : z ∈ S.W then x (S.proj ⟨z, hz⟩) / Nat.card S.U else 0

theorem lift_inside (x : ZMod S.p → ℝ) (z : S.W) :
    S.lift x z = x (S.proj z) / Nat.card S.U :=
  dif_pos z.property

theorem lift_outside (x : ZMod S.p → ℝ) {z : G} (hz : z ∉ S.W) :
    S.lift x z = 0 :=
  dif_neg hz

/-- Average translated copies on the quotient to count all fibres at once. -/
theorem sum_proj [Finite G] [Fintype S.W] (F : ZMod S.p → ℝ) :
    ∑ z : S.W, F (S.proj z) = (Nat.card S.U : ℝ) * ∑ a, F a := by
  have shift (a : ZMod S.p) :
      ∑ z : S.W, F (S.proj z + a) = ∑ z : S.W, F (S.proj z) := by
    obtain ⟨w, rfl⟩ := S.onto a
    refine Fintype.sum_equiv (Equiv.addRight w) _ _ fun z => ?_
    change F (S.proj z + S.proj w) = F (S.proj (z + w))
    rw [map_add]
  have shift' (z : S.W) : ∑ a, F (S.proj z + a) = ∑ a, F a :=
    Equiv.sum_comp (Equiv.addLeft (S.proj z)) F
  have hp : (0 : ℝ) < S.p := by exact_mod_cast S.prime.pos
  apply mul_left_cancel₀ hp.ne'
  calc
    _ = ∑ a : ZMod S.p, ∑ z : S.W, F (S.proj z + a) := by
      simp only [shift, sum_const, card_univ, nsmul_eq_mul, ZMod.card]
    _ = (Nat.card S.W : ℝ) * ∑ a, F a := by
      rw [sum_comm]
      simp only [shift', sum_const, card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ = _ := by rw [S.card_W, Nat.cast_mul, mul_assoc]

variable [Fintype G]

/-- A test of the lifted mass is evaluated at the original atom divided by
the fibre size. The outside terms disappear even when the test is nonzero at zero. -/
theorem lift_test (x : ZMod S.p → ℝ) (F : ℝ → ℝ) :
    ∑ z, S.lift x z * F (S.lift x z) =
      ∑ a, x a * F (x a / Nat.card S.U) := by
  classical
  have hu : (0 : ℝ) < Nat.card S.U := by exact_mod_cast Nat.card_pos
  rw [sum_inside S.W _ (fun z hz => by rw [S.lift_outside x hz, zero_mul])]
  simp only [S.lift_inside]
  rw [S.sum_proj (fun a => x a / Nat.card S.U * F (x a / Nat.card S.U)), mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_assoc, mul_div_cancel₀ _ hu.ne']

theorem lift_law {x : ZMod S.p → ℝ} (hx : IsLaw x) : IsLaw (S.lift x) := by
  constructor
  · intro z
    by_cases hz : z ∈ S.W
    · rw [show z = (⟨z, hz⟩ : S.W).val from rfl, S.lift_inside]
      exact div_nonneg (hx.1 _) (by positivity)
    · exact (S.lift_outside x hz).ge
  · simpa only [mul_one, hx.2] using S.lift_test x (fun _ => 1)

theorem H_lift {x : ZMod S.p → ℝ} (hx : IsLaw x) :
    H (S.lift x) = S.a + H x := by
  have hu : (0 : ℝ) < Nat.card S.U := by exact_mod_cast Nat.card_pos
  calc
    H (S.lift x) = ∑ i, x i * (-log (x i / Nat.card S.U)) :=
      S.lift_test x (fun t => -log t)
    _ = ∑ i, (x i * S.a + x i * (-log (x i))) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : x i = 0
      · rw [hi, zero_mul, zero_mul, zero_mul, add_zero]
      · rw [log_div hi hu.ne', neg_sub, sub_eq_add_neg, mul_add]
        rfl
    _ = _ := by rw [sum_add_distrib, ← sum_mul, hx.2, one_mul, H]

/-- Uniform lifting is a homomorphism for convolution, even for signed data. -/
theorem conv_lift (x y : ZMod S.p → ℝ) :
    conv (S.lift x) (S.lift y) = S.lift (conv x y) := by
  classical
  have hu : (0 : ℝ) < Nat.card S.U := by exact_mod_cast Nat.card_pos
  funext z
  unfold conv
  rw [sum_inside S.W _ (fun t ht => by rw [S.lift_outside x ht, zero_mul])]
  by_cases hz : z ∈ S.W
  · let w : S.W := ⟨z, hz⟩
    let F := fun t => x t * y (S.proj w - t)
    calc
      _ = ∑ t : S.W, F (S.proj t) / ((Nat.card S.U : ℝ) * Nat.card S.U) := by
        refine sum_congr rfl fun t _ => ?_
        change S.lift x t * S.lift y (w - t : S.W) = _
        rw [S.lift_inside, S.lift_inside, map_sub, div_mul_div_comm]
      _ = (∑ t, F t) / Nat.card S.U := by
        rw [← sum_div, S.sum_proj F]
        exact mul_div_mul_left _ _ hu.ne'
      _ = _ := (S.lift_inside (conv x y) w).symm
  · rw [S.lift_outside _ hz]
    refine sum_eq_zero fun t _ => ?_
    have ht : z - t.val ∉ S.W := fun he => hz (by simpa using S.W.add_mem he t.property)
    rw [S.lift_outside y ht, mul_zero]

/-- Independent lifts add precisely the logarithm of the kernel order to
each of the three entropies. -/
theorem lift_pair {x y : ZMod S.p → ℝ} (hx : IsLaw x) (hy : IsLaw y) :
    ∃ X Y : G → ℝ, IsLaw X ∧ IsLaw Y ∧ H X = S.a + H x ∧
      H Y = S.a + H y ∧ Hsum X Y = S.a + Hsum x y := by
  refine ⟨S.lift x, S.lift y, S.lift_law hx, S.lift_law hy, S.H_lift hx, S.H_lift hy, ?_⟩
  rw [Hsum, S.conv_lift]
  exact S.H_lift (hx.conv hy)

end EntropySubgroups.Section.Step
