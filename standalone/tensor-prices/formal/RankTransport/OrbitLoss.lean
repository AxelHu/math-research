module
public import RankTransport.OrbitLaw

/-!
# No hidden linear row on an antipodal basis has smaller error
-/

@[expose] public section

namespace PhasePrices.RankTransport
noncomputable section
open Finset Module Submodule
open scoped Classical

open PhasePrices.SquareRepair

variable {I : Type*} [Fintype I] [DecidableEq I]

variable {K : Type*} [Field K]

lemma detects_column (a : I → I → Bool) (ha : IsUnit (signTable K a).det)
    (r : I → K) (hr : r ≠ 0) :
    ∃ i, (∑ j, r j * signVector K (a i) j) ≠ 0 := by
  by_contra! h
  have hi := Matrix.vecMul_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr ha)
  apply hr
  apply hi
  simp only [Matrix.zero_vecMul]
  funext i
  exact h i

omit [DecidableEq I] in
lemma miss_center (a : I → I → Bool) (r : I → K) (z : K) (i : I)
    (hz : 2*z = ∑ k, r k) (hi : (∑ j, r j * signVector K (a i) j) ≠ 0) :
    doubleMiss a r z i = 2 := by
  have h (b : Bool) : readWord (antipode (a i) b) r ≠ z := by
    intro hv
    have he := signed_read (antipode (a i) b) r
    rw [hv,hz,sub_self] at he
    simp only [sign_antipode,mul_left_comm (r _),← mul_sum] at he
    cases b <;> simp [hi] at he
  unfold doubleMiss missedAt
  rw [ite_eq_right (h true),ite_eq_right (h false)]
  norm_num

omit [DecidableEq I] in
lemma miss_away (a : I → I → Bool) (r : I → K) (z : K) (i : I)
    (hz : 2*z ≠ ∑ k, r k) :
    1 ≤ doubleMiss a r z i := by
  unfold doubleMiss missedAt
  split
  · rename_i h
    split
    · rename_i h'
      have he := antipodal_read (a i) r
      rw [h,h',← two_mul] at he
      exact False.elim (hz he)
    norm_num
  split <;> norm_num

lemma orbit_lower (a : I → I → Bool) (ha : IsUnit (signTable K a).det)
    (hI : 2 ≤ Fintype.card I) (r : I → K) (hr : r ≠ 0) (z : K) :
    1 / (Fintype.card I : ℝ) ≤ rowLoss (orbitLaw a) r z := by
  rw [loss_orbit a (orbit_injective a ha),← unit_error]
  apply mul_le_mul_of_nonneg_left _ (pairMass_nn I)
  by_cases hz : 2*z = ∑ k, r k
  · obtain ⟨i,hi⟩ := detects_column a ha r hr
    exact (miss_center a r z i hz hi).symm.trans_le
      (single_le_sum (fun j _ => doubleMiss_nn _ _ _ j) (mem_univ i))
  have hh := sum_le_sum (s := univ) fun i _ => miss_away a r z i hz
  rw [sum_const,card_univ,nsmul_eq_mul,mul_one] at hh
  exact le_trans (by exact_mod_cast hI : (2 : ℝ) ≤ Fintype.card I) hh

lemma dual_hits (a : I → I → Bool) (ha : IsUnit (signTable K a).det)
    (hK : (2 : K) ≠ 0) (i j : I) (h : i ≠ j) (b : Bool) :
    readWord (antipode (a j) b) ((signTable K a)⁻¹ i) =
      (∑ k, (signTable K a)⁻¹ i k) / 2 := by
  have he := inverse_reads a ha i j b
  rw [signed_read,ite_eq_right h,mul_zero,sub_eq_zero] at he
  rw [eq_div_iff hK,mul_comm]
  exact he

lemma orbit_upper (a : I → I → Bool) (ha : IsUnit (signTable K a).det)
    (hK : (2 : K) ≠ 0) (i : I) :
    rowLoss (orbitLaw a) ((signTable K a)⁻¹ i) ((∑ k, (signTable K a)⁻¹ i k) / 2) ≤
      1 / (Fintype.card I : ℝ) := by
  rw [loss_orbit a (orbit_injective a ha),← unit_error]
  apply mul_le_mul_of_nonneg_left _ (pairMass_nn I)
  rw [sum_eq_single i]
  · unfold doubleMiss missedAt
    split <;> split <;> norm_num
  · intro j _ hj
    unfold doubleMiss missedAt
    simp only [dual_hits a ha hK i j (Ne.symm hj),↓reduceIte,zero_add]
  simp

end
end PhasePrices.RankTransport
