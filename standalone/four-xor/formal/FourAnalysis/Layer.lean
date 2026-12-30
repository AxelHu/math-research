module

public import FourAnalysis.Centre
public import FourAnalysis.Covering

@[expose] public section

/-!
# Passing from a graph inside a coset to the commuting layer
-/

namespace FourAnalysis.Inversion

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

open scoped Classical

variable {Y : Type*} [AddCommGroup Y] [Fintype Y]

def inCoset (A : Finset Y) (H : AddSubgroup Y) (u : Y) : Finset H :=
  univ.filter (fun v : H => u+v.val ∈ A)

lemma mem_coset (A : Finset Y) (H : AddSubgroup Y) (u : Y) (v : H) :
    v ∈ inCoset A H u ↔ u+v.val ∈ A := by
  simp only [inCoset, mem_filter, mem_univ, true_and]

lemma inCoset_card (A : Finset Y) (H : AddSubgroup Y) (u : Y) :
    (inCoset A H u).card = (slice A H u).card := by
  refine card_bij (fun v _ => u+v.val) ?_ ?_ ?_
  · intro v hv
    refine mem_filter.mpr ⟨(mem_coset A H u v).mp hv, ?_⟩
    simpa only [add_sub_cancel_left] using v.property
  · intro v _ w _ h
    exact Subtype.ext (add_left_cancel h)
  · intro y hy
    obtain ⟨ha, hh⟩ := mem_filter.mp hy
    refine ⟨⟨y-u, hh⟩, ?_, add_sub_cancel _ _⟩
    rw [mem_coset]
    simpa only [add_sub_cancel] using ha

lemma big_coset (A : Finset Y) (H : AddSubgroup Y) :
    ∃ u, A.card ≤ H.index * (inCoset A H u).card := by
  let f := QuotientAddGroup.mk' H
  obtain ⟨z, -, hz⟩ := exists_max_image (univ : Finset (Y ⧸ H))
    (fun b => (A.filter (fun a => f a = b)).card) univ_nonempty
  obtain ⟨u, hu⟩ := QuotientAddGroup.mk'_surjective H z
  refine ⟨u, ?_⟩
  have hA := card_eq_sum_card_fiberwise
    (f := f) (s := A) (t := univ) (fun _ _ => mem_univ _)
  have h := hA.le.trans (sum_le_card_nsmul _ _ _ hz)
  rw [← hu, card_univ, smul_eq_mul] at h
  simp only [f, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_iff_sub_mem] at h
  rw [AddSubgroup.index_eq_card, Nat.card_eq_fintype_card, inCoset_card]
  exact h

lemma index_scale (H : AddSubgroup Y) {α : ℝ}
    (hα : α ≤ (Fintype.card H : ℝ) / Fintype.card Y) :
    α * H.index ≤ 1 := by
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (Fintype.card Y : ℝ))
  have he : (Fintype.card H : ℝ) * H.index = Fintype.card Y := by
    simpa only [Nat.card_eq_fintype_card, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ℝ) H.card_mul_index
  rw [mul_one, ← mul_assoc, mul_comm _ α]
  exact (mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp hα)
    (Nat.cast_nonneg _)).trans_eq he

variable {X : Type*} [AddCommGroup X] [Fintype X] {ε : ℝ} {d : ℕ}
  {A : Finset (Space X)} {H : AddSubgroup (Space X)} {u : Space X}
  {f : X → ℂ}

lemma translated_amp (f : X → ℂ) (u v : Space X) :
    ‖amp (u+v) f f‖ = ‖amp v f (weyl (-u) f)‖ := by
  rw [gram_norm, sub_neg_eq_add, add_comm]

lemma coset_centre_index (he : 0 < ε) (hf : Bounded f)
    (hw : ∀ w ∈ A, ε ≤ ‖amp w f f‖ ^ 2)
    (hH : Fintype.card H ≤ Fintype.card X)
    (hs : ε ^ d * Fintype.card X ≤ (slice A H u).card) :
    ε ^ (2 * (d+1)) * (centre H).index ≤ 1 := by
  apply index_scale
  rw [mul_comm 2, pow_mul]
  refine (pow_le_pow_left₀ (by positivity) ?_ 2).trans
    (centre_bound H hf (weyl_bounded (-u) hf))
  rw [Fintype.expect_eq_sum_div_card, le_div_iff₀ (by positivity)]
  let q := fun v : H => ‖amp v.val f (weyl (-u) f)‖ ^ 2
  calc
    _ ≤ ε ^ (d+1) * Fintype.card X :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hH) (by positivity)
    _ = ε ^ d * Fintype.card X * ε := by rw [pow_succ]; ring
    _ ≤ ((inCoset A H u).card : ℝ) * ε := by
      rw [inCoset_card]
      exact mul_le_mul_of_nonneg_right hs he.le
    _ ≤ ∑ v ∈ inCoset A H u, q v := by
      rw [← nsmul_eq_mul]
      refine card_nsmul_le_sum _ _ _ (fun v hv => ?_)
      simpa only [translated_amp f u v.val, q] using hw _ ((mem_coset _ _ _ _).mp hv)
    _ ≤ ∑ v, q v := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)

def layerCost (d : ℕ) : ℕ := 2 * (d+1) + d

theorem commuting_slice (he : 0 < ε) (hf : Bounded f)
    (hw : ∀ w ∈ A, ε ≤ ‖amp w f f‖ ^ 2)
    (hi : Set.InjOn Prod.fst (A : Set (Space X)))
    (hH : Fintype.card H ≤ Fintype.card X)
    (hs : ε ^ d * Fintype.card X ≤ (slice A H u).card) :
    ∃ (T : Finset (centre H)) (g : X → ℂ), Bounded g ∧
      ε ^ layerCost d * Fintype.card X ≤ T.card ∧
      Set.InjOn (fun r => (inclusion H r).1) (T : Set (centre H)) ∧
      ∀ r ∈ T, ε ≤ ‖amp (inclusion H r) f g‖ ^ 2 := by
  have hidx := coset_centre_index he hf hw hH hs
  obtain ⟨v, hv⟩ := big_coset (inCoset A H u) (centre H)
  let T := inCoset (inCoset A H u) (centre H) v
  let w := u + v.val
  have hm (r : centre H) (hr : r ∈ T) : w + inclusion H r ∈ A := by
    rw [mem_coset, mem_coset] at hr
    simpa only [w, inclusion, AddMonoidHom.comp_apply, AddSubgroup.coe_subtype,
      AddSubgroup.coe_add, add_assoc] using hr
  refine ⟨T, weyl (-w) f, weyl_bounded _ hf, ?_, ?_, ?_⟩
  · rw [inCoset_card] at hv
    calc
      _ = ε ^ (2 * (d+1)) * (ε ^ d * Fintype.card X) := by rw [layerCost, pow_add, mul_assoc]
      _ ≤ ε ^ (2 * (d+1)) * ((centre H).index * (T.card : ℝ)) :=
        mul_le_mul_of_nonneg_left (hs.trans (by exact_mod_cast hv)) (by positivity)
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_of_le_one_left (Nat.cast_nonneg _) hidx
  · intro r hr s hs' hp
    have hh := hi (hm r hr) (hm s hs') (by simp only [Prod.fst_add, hp])
    exact Subtype.ext (Subtype.ext (add_left_cancel hh))
  · intro r hr
    rw [← translated_amp]
    exact hw _ (hm r hr)

end
end FourAnalysis.Inversion
