import PhaseScales.Principal
import PhaseScales.Reduction

/-!
# Stability of rank and maximal principal minors under conjugate reduction

Choose a maximal nonsingular principal submatrix *after* specialization.
Only minors up to the upper bound for the specialized ranks have to be
controlled. No assumption about the characteristic-zero rank is needed.
-/

namespace PhaseScales

open Matrix

universe u

variable {p B C N : ℕ} {t : ZMod p} {I : Type u} {J : Type*}

/-- Entrywise reduction labelled by the chosen root. -/
def spec (ht : t ^ 2 = 2) (A : Matrix I J OrderTwo) : Matrix I J (ZMod p) :=
  A.map (reduceTwo ht)

theorem spec_symm (ht : t ^ 2 = 2) {A : Matrix I I OrderTwo} (h : A.IsSymm) :
    (spec ht A).IsSymm := h.map _

theorem det_spec [Fintype J] [DecidableEq J] (ht : t ^ 2 = 2) (A : Matrix I I OrderTwo)
    (f g : J → I) :
    ((spec ht A).submatrix f g).det = reduceTwo ht (A.submatrix f g).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  rfl

variable [Fact p.Prime] [Fintype I]

/-- A nonzero minor in one specialization stays nonzero in the other
whenever its size is bounded by N. -/
theorem minor_transfer [Fintype J] [DecidableEq J] (ht : t ^ 2 = 2)
    (A : Matrix I I OrderTwo) (hC : 0 < C) (h : ∀ j, ∑ i, weight (A i j) ≤ C)
    (hp : (C ^ N) ^ 2 < p) (hJ : Fintype.card J ≤ N)
    (f g : J → I) (hf : Function.Injective f) :
    ((spec ht A).submatrix f g).det ≠ 0 ↔
      ((spec (neg_root ht) A).submatrix f g).det ≠ 0 := by
  have hb := (weight_minor_card A h f g hf).trans (Nat.pow_le_pow_right hC hJ)
  have hn := lt_of_le_of_lt ((norm_le_sq_weight _).trans (Nat.pow_le_pow_left hb 2)) hp
  rw [det_spec, det_spec, ne_eq, ne_eq, reduceTwo_eq_zero_iff ht hn,
    reduceTwo_eq_zero_iff (neg_root ht) hn]

/-- One-sided transfer starting with a maximal nonsingular principal minor. -/
theorem spec_rank_le (ht : t ^ 2 = 2) (A : Matrix I I OrderTwo) (hs : A.IsSymm)
    (hC : 0 < C) (h : ∀ j, ∑ i, weight (A i j) ≤ C) (hp : (C ^ N) ^ 2 < p)
    (hN : (spec ht A).rank ≤ N) :
    (spec ht A).rank ≤ (spec (neg_root ht) A).rank := by
  obtain ⟨J, hJ, dJ, f, hf, he, hm⟩ := exists_max_principal _ (spec_symm ht hs)
  rw [← he]
  exact minor_size_le _ f f
    ((minor_transfer ht A hC h hp (he.trans_le hN) f f hf).mp hm)

theorem spec_rank_eq (ht : t ^ 2 = 2) (A : Matrix I I OrderTwo) (hs : A.IsSymm)
    (hC : 0 < C) (h : ∀ j, ∑ i, weight (A i j) ≤ C) (hp : (C ^ N) ^ 2 < p)
    (hN : (spec ht A).rank ≤ N) (hN' : (spec (neg_root ht) A).rank ≤ N) :
    (spec ht A).rank = (spec (neg_root ht) A).rank := by
  apply le_antisymm (spec_rank_le ht A hs hC h hp hN)
  obtain ⟨J, hJ, dJ, f, hf, he, hm⟩ :=
    exists_max_principal _ (spec_symm (neg_root ht) hs)
  rw [← he]
  exact minor_size_le _ f f
    ((minor_transfer ht A hC h hp (he.trans_le hN') f f hf).mpr hm)

/-- A common principal minor of maximal size with matching quadratic
characters. The chosen rows are the same on both sides. -/
theorem common_principal (ht : t ^ 2 = 2) (A : Matrix I I OrderTwo) (hs : A.IsSymm)
    (hC : 0 < C) (h : ∀ j, ∑ i, weight (A i j) ≤ C) (hp : (C ^ N) ^ 2 < p)
    (hN : (spec ht A).rank ≤ N) (hN' : (spec (neg_root ht) A).rank ≤ N)
    (hb : NormBox p (C ^ N)) :
    ∃ (J : Type u) (_ : Fintype J) (_ : DecidableEq J) (f : J → I),
      Function.Injective f ∧ Fintype.card J = (spec ht A).rank ∧
      Fintype.card J = (spec (neg_root ht) A).rank ∧
      ((spec ht A).submatrix f f).det ≠ 0 ∧
      ((spec (neg_root ht) A).submatrix f f).det ≠ 0 ∧
      quadraticChar (ZMod p) ((spec ht A).submatrix f f).det =
        quadraticChar (ZMod p) ((spec (neg_root ht) A).submatrix f f).det := by
  obtain ⟨J, hJ, dJ, f, hf, he, hm⟩ := exists_max_principal _ (spec_symm ht hs)
  have hJ' := he.trans_le hN
  refine ⟨J, hJ, dJ, f, hf, he, he.trans (spec_rank_eq ht A hs hC h hp hN hN'), hm,
    (minor_transfer ht A hC h hp hJ' f f hf).mp hm, ?_⟩
  rw [det_spec, det_spec]
  exact reduceTwo_char_eq ht hp hb
    ((weight_minor_card A h f f hf).trans (Nat.pow_le_pow_right hC hJ'))

end PhaseScales
