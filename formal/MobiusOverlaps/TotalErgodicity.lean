import MobiusOverlaps.Recurrence
import Mathlib.Dynamics.Ergodic.Ergodic

/-! Total ergodicity follows from the large-lag intersection
bound. The alphabet need not be finite. -/

noncomputable section
open MeasureTheory Set Filter
namespace MobiusOverlaps.Cuts

variable {A : Type*}

theorem shift_add (b c : ℤ) :
    (shift (A := A) (b+c)) = shift c ∘ shift b := by
  funext x i
  simp [shift,add_assoc,add_comm b c]

@[simp] theorem shift_zero : shift (A := A) 0 = id := by
  funext x i
  simp [shift]

theorem shift_iterate (b : ℤ) (n : ℕ) :
    (shift (A := A) b)^[n] = shift ((n:ℤ)*b) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ',ih,Nat.cast_succ,add_mul,one_mul,shift_add]

namespace Process

variable [MeasurableSpace A] (p : Process A)

theorem invariant_trivial {b : ℤ} (hb : 0 < b) {S : Set (Path A)} (hs : MeasurableSet S)
    (inv : shift b ⁻¹' S = S) : p.law S = 0 ∨ p.law Sᶜ = 0 := by
  by_contra! fail
  have ha : 0 < p.law.real S := ENNReal.toReal_pos fail.1 (measure_ne_top _ _)
  have ht : 0 < p.law.real Sᶜ := ENNReal.toReal_pos fail.2 (measure_ne_top _ _)
  obtain ⟨c,hc,lag⟩ := p.lower_recurrence ha ht
  obtain ⟨k,hk⟩ := eventually_atTop.1 (lag S Sᶜ hs hs.compl le_rfl le_rfl)
  have all (n : ℕ) : shift ((n:ℤ)*b) ⁻¹' S = S := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,add_mul,one_mul,shift_add,preimage_comp,inv,ih]
  have bound : k ≤ (k.toNat:ℤ)*b := by
    have a : k ≤ (k.toNat:ℤ) := by omega
    nlinarith [show (1:ℤ) ≤ b by omega]
  have bad := hk _ bound
  rw [preimage_compl,all,inter_compl_self,measureReal_empty] at bad
  exact hc.not_ge bad

theorem ergodic {b : ℤ} (hb : b ≠ 0) : Ergodic (shift b) p.law := by
  refine ⟨⟨measurable_shift _,p.stationary _⟩,⟨?_⟩⟩
  intro S hs inv
  rw [eventuallyConst_set',ae_eq_empty,ae_eq_univ]
  rcases lt_or_gt_of_ne hb with neg|pos
  · apply p.invariant_trivial (neg_pos.mpr neg) hs
    calc
      _ = shift (-b) ⁻¹' (shift b ⁻¹' S) := by rw [inv]
      _ = S := by rw [←preimage_comp,←shift_add,neg_add_cancel,shift_zero,preimage_id_eq,id_eq]
  · exact p.invariant_trivial pos hs inv

theorem ergodic_power {n : ℕ} (hn : 0 < n) :
    Ergodic (shift 1)^[n] p.law := by
  rw [shift_iterate,mul_one]
  exact p.ergodic (by omega)

end Process
end MobiusOverlaps.Cuts
