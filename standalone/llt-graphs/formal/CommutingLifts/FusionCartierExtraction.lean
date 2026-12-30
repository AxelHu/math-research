module
public import CommutingLifts.FusionCartierBasis
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Coefficient extraction preserves a normalized pivot
-/

@[expose] public section

namespace CommutingLifts
noncomputable section

namespace FusionCartier

open Finset
open scoped Classical

variable {K ι I : Type*} [Field K] [Fintype I]

/-- H describes which tuples contribute to a given output column. For a
Laurent chart this means that the sum of the exponents is the arity times
the output exponent. -/
def PreservesWeight (H : ι → (I → ι) → Prop) (w : ι → ℤ) : Prop :=
  ∀ x u, H x u → ∑ t, w (u t) = (Fintype.card I : ℤ) * w x

def tupleTerm (H : ι → (I → ι) → Prop) (v : I → ι → K) (x : ι) (u : I → ι) : K :=
  if H x u then ∏ t, v t (u t) else 0

variable {H : ι → (I → ι) → Prop} {v : I → ι → K} {x : ι}

theorem term_ne_zero {u : I → ι} (h : tupleTerm H v x u ≠ 0) :
    H x u ∧ ∀ t, v t (u t) ≠ 0 := by
  by_cases hu : H x u
  · rw [tupleTerm, ite_eq_left hu] at h
    exact ⟨hu, fun t => prod_ne_zero_iff.mp h t (mem_univ _)⟩
  exact (h (by simp [tupleTerm, hu])).elim

variable [Fintype ι]

def extract (H : ι → (I → ι) → Prop) (v : I → ι → K) (x : ι) : K :=
  ∑ u : I → ι, tupleTerm H v x u

theorem support_extract (h : extract H v x ≠ 0) :
    ∃ u, H x u ∧ ∀ t, v t (u t) ≠ 0 := by
  obtain ⟨u, _, hu⟩ := exists_ne_zero_of_sum_ne_zero h
  exact ⟨u, term_ne_zero hu⟩

variable [LinearOrder ι] {w : ι → ℤ} {a : ι}

omit [Fintype ι] in
theorem term_le_pivot (hw : StrictMono w) (hH : PreservesWeight H w)
    (hp : ∀ t, Pivot a (v t)) {u : I → ι}
    (h : tupleTerm H v x u ≠ 0) (hx : a ≤ x) :
    u = fun _ => a := by
  obtain ⟨hhit, hv⟩ := term_ne_zero h
  have ht (t : I) : u t ≤ a := le_of_not_gt fun hlt => hv t ((hp t).2 _ hlt)
  funext t
  by_contra hne
  have hlt : ∑ j, w (u j) < ∑ _ : I, w a :=
    sum_lt_sum (fun j _ => hw.monotone (ht j))
      ⟨t, mem_univ _, hw (lt_of_le_of_ne (ht t) hne)⟩
  rw [hH x u hhit, sum_const, card_univ, nsmul_eq_mul] at hlt
  exact (not_le.mpr hlt) (mul_le_mul_of_nonneg_left (hw.monotone hx) (by positivity))

theorem pivot_extract [Nonempty I] (hw : StrictMono w) (hH : PreservesWeight H w)
    (hd : H a (fun _ => a)) (hp : ∀ t, Pivot a (v t)) : Pivot a (extract H v) := by
  have hzero (j : ι) (hj : a ≤ j) (u : I → ι) (hne : u ≠ fun _ => a) :
      tupleTerm H v j u = 0 := by
    by_contra hn
    exact hne (term_le_pivot hw hH hp hn hj)
  constructor
  · rw [extract, sum_eq_single_of_mem (fun _ => a) (mem_univ _) (fun u _ => hzero a le_rfl u)]
    rw [tupleTerm, ite_eq_left hd]
    exact prod_eq_one (fun t _ => (hp t).1)
  · intro j hj
    rw [extract, sum_eq_single_of_mem (fun _ => a) (mem_univ _) (fun u _ => hzero j hj.le u)]
    have hn : ¬ H j (fun _ => a) := by
      intro he
      have hs := hH _ _ he
      rw [sum_const, card_univ, nsmul_eq_mul] at hs
      exact (ne_of_lt (mul_lt_mul_of_pos_left (hw hj)
        (show 0 < (Fintype.card I : ℤ) by exact_mod_cast Fintype.card_pos))) hs
    exact ite_eq_right hn

end FusionCartier

end
end CommutingLifts
