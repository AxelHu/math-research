module

public import OrderedStrategy.Modular
public import OrderedStrategy.Construction

@[expose] public section

/-!
# Different thresholds for field-valued and prime-square-valued locality

A single block can interpolate any function of its low digit and the
common total as a sum over slopes, with values modulo p. For two blocks
this includes the carry of the two low digits. It follows that embedding
the answer group in the group of prime-square phases restores locality
exactly at two blocks. With three or more blocks no embedding suffices.
-/

namespace OrderedPhases.Strategy

open Finset OrderedPhases.Defect

variable {p : ℕ} [Fact p.Prime]

/-- Exactly one slope contributes unless y = r. In that exceptional case
the number of solutions is zero or p. -/
theorem slope_count (g y r : ZMod p) :
    (∑ a : ZMod p, if g+a*y = a*r then (1 : ZMod p) else 0) =
      if r = y then 0 else 1 := by
  by_cases he : r = y
  · subst r
    simp [ZMod.card, nsmul_eq_mul]
  have h : ∀ a : ZMod p, g+a*y = a*r ↔ a = g/(r-y) := by
    intro a
    rw [eq_div_iff (sub_ne_zero.mpr he), mul_sub, sub_eq_iff_eq_add, eq_comm]
  simp only [h, ite_eq_right he, sum_ite_eq', mem_univ, ite_true]

/-- The contribution of one slope to a prescribed function of the
block's low digit f and the total y. -/
def lookup (φ : ZMod p → ZMod p → ZMod p) (a f h : ZMod p) : ZMod p :=
  (if a = 0 then ∑ r, φ f r else 0) -
  ∑ r : ZMod p, (if h = a*r then (1 : ZMod p) else 0) * φ f r

theorem sum_lookup (φ : ZMod p → ZMod p → ZMod p) (f g y : ZMod p) :
    ∑ a, lookup φ a f (g+a*y) = φ f y := by
  unfold lookup
  rw [sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_univ _), sum_comm]
  simp only [← sum_mul, slope_count, ← sum_sub_distrib]
  rw [sum_eq_single_of_mem y (mem_univ _)]
  · simp
  intro r _ hr
  simp [hr]

variable {I : Type} [DecidableEq I] [Fintype I]
    {Y : Type} [CommGroup Y] (v : Digits p Y)

/-- Interpolation at a single block works with any number of other blocks. -/
theorem lookup_local (k : I) (φ : ZMod p → ZMod p → ZMod p) :
    Local (fun (j : I × ZMod p) x => readout v j x)
      (fun x => φ (v.low (x k)) (total (rowLow v x))) := by
  refine ⟨fun j y => if j.1 = k then lookup φ j.2 (v.low y) (v.high y) else 0, fun x => ?_⟩
  rw [Fintype.sum_prod_type, sum_eq_single_of_mem k (mem_univ _)]
  · simp only [ite_true, readout, MonoidHom.coe_mk, OneHom.coe_mk, v.low_shift,
      v.high_shift, sum_lookup]
  intro i _ hi
  simp only [ite_eq_right hi, sum_const_zero]

theorem local_singleton [Nonempty I] (hi : Fintype.card I ≤ 1)
    {A : Type*} [AddCommGroup A] (q : (I → Y) → A) :
    Local (fun (j : I × ZMod p) x => readout v j x) q := by
  obtain ⟨k⟩ := ‹Nonempty I›
  refine ⟨fun j y => if j = (k,0) then q (fun _ => y) else 0, fun x => ?_⟩
  rw [sum_ite_eq', ite_eq_left (mem_univ _)]
  congr 1
  funext i
  change x i = x k * v.shift (0 * _)
  rw [zero_mul, v.shift_zero, mul_one, Fintype.card_le_one_iff.mp hi i k]

/-- Two blocks suffice to recover the common phase after embedding the
field additively into Z/(p²). -/
theorem scaled_local_two (hi : Fintype.card I = 2) :
    Local (fun (j : I × ZMod p) x => readout v j x) (scale p ∘ target v) := by
  obtain ⟨k,l,hne,hu⟩ := card_eq_two.mp ((card_univ (α := I)).trans hi)
  let φ : ZMod p → ZMod p → ZMod p := fun f r => carry f (r-f)
  obtain ⟨c,hc⟩ := lookup_local v k φ
  refine ⟨fun j y =>
    (if j.2 = 0 then phase (v.low y) else 0) -
    phase (offset j.2 (v.low y) (v.high y)) - scale p (c j y), fun x => ?_⟩
  have ht : total (rowLow v x) = v.low (x k) + v.low (x l) := by
    rw [total, hu, sum_pair hne]
    rfl
  have hφ : (carry (v.low (x k)) (v.low (x l)) : ZMod p) =
      ∑ j, c j (readout v j x) := by
    rw [← hc x]
    simp only [ht, φ, add_sub_cancel_left]
  have hl : (∑ j : I × ZMod p, if j.2 = 0 then phase (v.low (readout v j x)) else 0) =
      phase (v.low (x k)) + phase (v.low (x l)) := by
    rw [Fintype.sum_prod_type]
    simp only [sum_ite_eq', mem_univ, ite_true, readout, MonoidHom.coe_mk, OneHom.coe_mk,
      v.low_shift]
    rw [hu, sum_pair hne]
  rw [Function.comp_apply, target, payoff_phase, sum_sub_distrib, sum_sub_distrib, hl,
    ← map_sum, ← hφ, ht, phase_carry]
  have ho : (∑ j : I × ZMod p,
        phase (offset j.2 (v.low (readout v j x)) (v.high (readout v j x)))) =
      ∑ j : I × ZMod p, phase (offset j.2 (rowLow v x j.1) (high (rowLow v x) (rowHigh v x) j)) := by
    simp only [readout, MonoidHom.coe_mk, OneHom.coe_mk, v.low_shift, v.high_shift,
      high, rowLow, rowHigh, Function.comp_apply]
  rw [ho]
  abel

theorem local_iff_one [Nonempty I] :
    Local (fun (j : I × ZMod p) x => readout v j x) (target v) ↔ Fintype.card I = 1 := by
  have hp : 0 < Fintype.card I := Fintype.card_pos
  constructor
  · intro h
    have hh : ¬2 ≤ Fintype.card I := fun hi => nonlocal_of_two v hi h
    omega
  exact fun hi => local_singleton v hi.le _

variable [Fintype Y] [DecidableEq Y]

theorem scaled_local_iff [Nonempty I] :
    Local (fun (j : I × ZMod p) x => readout v j x) (scale p ∘ target v) ↔
      Fintype.card I ≤ 2 := by
  constructor
  · contrapose!
    intro hi
    exact (readout_separates hi v id Function.injective_id).nonlocal_after_embedding
      (scale p) (scale_injective p)
  intro hi
  by_cases h : Fintype.card I = 2
  · exact scaled_local_two v h
  exact local_singleton v (by omega) _

theorem separates_iff [Nonempty I] :
    Separates (fun (j : I × ZMod p) x => readout v j x) (target v) ↔
      3 ≤ Fintype.card I := by
  constructor
  · intro h
    have hs := h.nonlocal_after_embedding (scale p) (scale_injective p)
    rw [scaled_local_iff] at hs
    omega
  intro hi
  exact readout_separates hi v id Function.injective_id

theorem annihilates_iff [Nonempty I] :
    (∀ n ∈ relations (fun (j : I × ZMod p) x => readout v j x), eval (target v) n = 0) ↔
      Fintype.card I ≤ 2 := by
  constructor
  · intro h
    by_contra! hi
    obtain ⟨_,n,hn,he⟩ := readout_separates hi v id Function.injective_id
    exact one_ne_zero (he.symm.trans (h n hn))
  intro hi n hn
  have h := local_vanishes ((scaled_local_iff (I := I) v).mpr hi) hn
  apply scale_injective p
  simpa only [eval_apply, Function.comp_apply, map_sum, map_zsmul, map_zero] using h

end OrderedPhases.Strategy
