module

public import FourAnalysis.Residual
public import FourAnalysis.Graph

@[expose] public section

/-!
# A global polynomial lower bound from a commuting layer
-/

namespace FourAnalysis.Inversion

noncomputable section
open Finset
open scoped BigOperators ComplexConjugate

open scoped Classical

private lemma pigeonhole {Y Z : Type*} [Fintype Z] [Nonempty Z] [DecidableEq Z]
    (T : Finset Y) (l : Y → Z) :
    ∃ z, T.card ≤ Fintype.card Z * (T.filter (fun x => l x = z)).card := by
  obtain ⟨z, -, hz⟩ := exists_max_image univ
    (fun a : Z => (T.filter (fun x => l x = a)).card) univ_nonempty
  refine ⟨z, ?_⟩
  have h := card_eq_sum_card_fiberwise
    (f := l) (s := T) (t := univ) (fun _ _ => mem_univ _)
  simpa only [card_univ, smul_eq_mul] using h.le.trans (sum_le_card_nsmul _ _ _ hz)

variable {X : Type*} [AddCommGroup X] [Fintype X] {ε : ℝ} {d m : ℕ}
  {H : AddSubgroup (Space X)} {T : Finset (centre H)} {f g : X → ℂ}

def residueCost (d m : ℕ) : ℕ := d * depth m * 2 + d

private lemma index_scale' (D : AddSubgroup X) {a : ℝ} (h : a * Fintype.card X ≤ Nat.card D) :
    a * D.index ≤ 1 := by
  rw [Nat.card_eq_fintype_card] at h
  exact index_scale D ((le_div_iff₀ (by positivity)).mpr h)

lemma many_equal_labels (hε : 0 < ε)
    (ht : ε ^ d * Fintype.card X ≤ T.card)
    (hi : Set.InjOn (base H) (T : Set (centre H)))
    {C : AddSubgroup X} (hc : Nat.card C ≤ (base H).range.index ^ depth m)
    (e : X →+ C) :
    ∃ l, ε ^ residueCost d m * Fintype.card X ≤
      ((T.filter (fun r => label H e r = l)).card : ℝ) := by
  have hT : T.card ≤ Fintype.card (base H).range := by
    refine (card_le_card_of_injOn (base H).rangeRestrict
      (t := univ) (fun _ _ => mem_univ _) ?_).trans (card_univ.le)
    exact fun _ ha _ hb he => hi ha hb (congrArg Subtype.val he)
  rw [← Nat.card_eq_fintype_card] at hT
  have hidx : ε ^ d * (base H).range.index ≤ 1 :=
    index_scale' _ (ht.trans (Nat.cast_le.mpr hT))
  have hl : ε ^ (d * depth m * 2) * Fintype.card (C × AddChar C ℂ) ≤ 1 := by
    rw [Nat.card_eq_fintype_card] at hc
    rw [Fintype.card_prod, AddChar.card_eq, Nat.cast_mul, ← sq (Fintype.card C : ℝ), pow_mul, ← mul_pow]
    apply pow_le_one₀ (by positivity)
    calc
      _ ≤ ε ^ (d * depth m) * ((base H).range.index : ℝ) ^ depth m :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hc) (by positivity)
      _ ≤ _ := by rw [pow_mul, ← mul_pow]; exact pow_le_one₀ (by positivity) hidx
  obtain ⟨l, hl'⟩ := pigeonhole T (label H e)
  refine ⟨l, ?_⟩
  rw [residueCost, pow_add, mul_assoc]
  refine (mul_le_mul_of_nonneg_left (ht.trans (Nat.cast_le.mpr hl')) (by positivity)).trans ?_
  rw [Nat.cast_mul, ← mul_assoc]
  apply mul_le_of_le_one_left (by positivity)
  simpa only [Fintype.card_prod, AddChar.card_eq] using hl

omit [AddCommGroup X] in
private lemma sum_subfamily {Z : Type*}
    {r : Z → X} {U : Finset Z} (hi : Set.InjOn r (U : Set Z)) {v : X → ℝ}
    (hv : ∀ x, 0 ≤ v x) (hw : ∀ z ∈ U, ε ≤ v (r z)) :
    ε * U.card ≤ ∑ x, v x := by
  calc
    _ ≤ ∑ z ∈ U, v (r z) := by
      rw [mul_comm, ← nsmul_eq_mul]
      exact card_nsmul_le_sum _ _ _ hw
    _ = ∑ x ∈ U.image r, v x := (sum_image hi).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun x _ _ => hv x)

theorem from_layer (hm : 0 < m) (hexp : ∀ x : X, m • x = 0) (hε : 0 < ε)
    (hf : Bounded f) (hg : Bounded g)
    (ht : ε ^ d * Fintype.card X ≤ T.card)
    (hi : Set.InjOn (base H) (T : Set (centre H)))
    (hw : ∀ r ∈ T, ε ≤ ‖amp (inclusion H r) f g‖ ^ 2) :
    ∃ u : X → ℂ, Quadratic u ∧ ε ^ (residueCost d m + 1) ≤ ‖𝔼 x, f x * conj (u x)‖ := by
  obtain ⟨C, e, p, hc, hp⟩ := correction (base H).range hm hexp
  obtain ⟨q, hq, hd⟩ := extend_symmetric H p
  obtain ⟨l, hl⟩ := many_equal_labels hε ht hi hc e
  let U := T.filter (fun r => label H e r = l)
  let j := corrected q g p e l
  have hj : Bounded j := corrected_bounded hq hg p e l
  have hu : Set.InjOn (base H) (U : Set (centre H)) :=
    hi.mono (filter_subset _ _)
  have h' (r : centre H) (hr : r ∈ U) : ε ≤ ‖corr (f*q) j (base H r)‖ ^ 2 := by
    obtain ⟨ht', hl'⟩ := mem_filter.mp hr
    have h := hw _ ht'
    rw [to_correlation hp hq hd, hl'] at h
    exact h
  obtain ⟨ξ, hξ⟩ := correlation_large (f := f*q) hj
  obtain ⟨u, hq', he⟩ := freq_twisted f hq ξ
  refine ⟨u, hq', ?_⟩
  rw [← he]
  have hfq : Bounded (f*q) := hf.mul hq.bounded
  refine le_trans ?_ (le_trans hξ (pow_le_of_le_one (norm_nonneg _) (freq_bound hfq ξ) (by decide : 2 ≠ 0)))
  rw [Fintype.expect_eq_sum_div_card, le_div_iff₀ (by positivity)]
  calc
    _ = ε * (ε ^ residueCost d m * Fintype.card X) := by rw [pow_succ]; ring
    _ ≤ ε * U.card := mul_le_mul_of_nonneg_left hl hε.le
    _ ≤ _ := sum_subfamily hu (fun _ => sq_nonneg _) h'

end
end FourAnalysis.Inversion
