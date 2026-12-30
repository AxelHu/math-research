module

public import PricePlane.Limits
public import PricePlane.Copy

/-!
# The compressed measurement, entry by entry

No assumption on the output family is needed. The records are regrouped
from local strings to complete words. Projection at both endpoints to
one type, followed by controlled sorting, leaves the same ordered output
and a normalized, independent diagonal tag.
-/

@[expose] public section
noncomputable section
namespace PhasePrices.Plane

open Fintype Real

namespace Layout

variable {Z : Type*} {m : ℕ} [Fintype Z] [DecidableEq Z] (L : Layout Z m)

def rename : ((z : Z) → Fin (L.q z)) ≃ Fin L.records :=
  equivOfCardEq (by rw [card_fin,card_pi]; simp [records])

def regroup (H : Type*) : ((z : Z) → H → Fin (L.q z)) ≃ (H → Fin L.records) :=
  (Equiv.piComm (fun z _ => Fin (L.q z))).trans ((Equiv.refl H).arrowCongr L.rename)

theorem regroup_apply {H : Type*} (x : (z : Z) → H → Fin (L.q z)) (j : H) :
    L.regroup H x j = L.rename (fun z => x z j) := rfl

end Layout

variable {I H S : Type*} [Fintype I] [DecidableEq I] [Fintype H] [DecidableEq H]

theorem type_projection (v : H → I) {V : Type*} [NormedAddCommGroup V] (a : (H → I) → V) :
    ∑ w : Words v, ‖a w.val‖ ^ 2 ≤ ∑ w, ‖a w‖ ^ 2 :=
  restriction_bound (Function.Embedding.subtype _) a

variable {D : S → Type*}

def repeated (U : I → ((s : S) → D s) → ℂ) (w y : H → I) (x : (s : S) → H → D s) :=
  if w = y then ∏ j, ((√(card I : ℝ) : ℂ)⁻¹ * U (w j) (fun s => x s j)) else 0

def aligned (U : I → ((s : S) → D s) → ℂ) (v : H → I) (w y : Words v)
    (x : (s : S) → H → D s) :=
  if w = y then (√(card (Words v) : ℝ) : ℂ)⁻¹ * ∏ j, U (v j) (fun s => x s j) else 0

theorem projection_scalar (q n h : ℕ) (hh : 0 < h) :
    (√(h / (q : ℝ)^n) : ℂ) * (√(h : ℝ) : ℂ)⁻¹ = ((√(q : ℝ) : ℂ)⁻¹)^n := by
  have hq : √((q : ℝ)^n) = √(q : ℝ)^n := by
    rw [← sqrt_sq (show 0 ≤ √(q : ℝ)^n by positivity),← pow_mul,
      mul_comm n, pow_mul, sq_sqrt (Nat.cast_nonneg _)]
  rw [sqrt_div (by positivity),hq,Complex.ofReal_div,Complex.ofReal_pow,
    div_eq_mul_inv,mul_right_comm,mul_inv_cancel₀ (by
      exact Complex.ofReal_ne_zero.mpr (by positivity)),one_mul,inv_pow]

theorem measurement (U : I → ((s : S) → D s) → ℂ) (v : H → I) (w y : Words v)
    (x : (s : S) → H → D s) :
    repeated U w.val y.val (fun s => pullback v w (D s) (x s)) =
      (√(card (Words v) / (card I : ℝ)^card H) : ℂ) * aligned U v w y x := by
  have hh : 0 < card (Words v) := card_pos_iff.mpr ⟨⟨v,rfl⟩⟩
  by_cases h : w = y
  · subst y
    rw [repeated,aligned,ite_eq_left rfl,ite_eq_left rfl,
      Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,joint_sort,
      ← mul_assoc,projection_scalar _ _ _ hh]
  · have h' : w.val ≠ y.val := fun he => h (Subtype.ext he)
    rw [repeated,aligned,ite_eq_right h,ite_eq_right h',mul_zero]

end PhasePrices.Plane
