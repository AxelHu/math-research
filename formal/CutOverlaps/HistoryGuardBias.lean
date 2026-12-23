import CutOverlaps.HistoryGuardDrift
import Mathlib.Algebra.Polynomial.Roots

/-! A polynomial perturbation breaks every neutral drift not coming
from isometric letters. This is an eventual statement for each place,
so it works recursively in a narrowing tree. -/
noncomputable section
open Set Filter Topology RealMultipliers MobiusOverlaps.Cuts
open scoped Classical
namespace CutOverlaps.History.Sets.Guard
variable {A : Type*} {q : Sim.Frame A} {Ω K : Set ℂ} {s : ℝ}
    {u w z : List A} {i j n : ℕ}

variable [Fintype A] (v : AbsoluteValue ℂ ℝ)

namespace Series
variable (r : Series q s)

def index (a : A) : ℕ := (Fintype.equivFin A a).val + 1

def weight (t : ℝ) (a : A) := t * (r.p a + t ^ index a)

theorem weight_nonneg {t : ℝ} (ht : 0 ≤ t) (a : A) : 0 ≤ r.weight t a :=
  mul_nonneg ht (add_nonneg (r.frequency a) (pow_nonneg ht _))

def bias (t : ℝ) := ∑ a, r.weight t a * Real.log (v (q.a a))

def change (q : Sim.Frame A) (t : ℝ) := ∑ a, Real.log (v (q.a a)) * t ^ index a

theorem bias_value (t : ℝ) : bias v r t = t * (drift v r + change v q t) := by
  unfold bias drift change
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => by rw [weight]; ring

theorem change_small : Tendsto (change v q) (𝓝[>] 0) (𝓝 0) := by
  have cont : Continuous (change v q) := by unfold change; fun_prop
  simpa only [change,index,zero_pow (Nat.succ_ne_zero _),mul_zero,Finset.sum_const_zero] using
    (cont.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto

theorem bias_small : Tendsto (bias v r) (𝓝[>] 0) (𝓝 0) := by
  simp_rw [funext (bias_value v r)]
  simpa only [zero_mul] using (tendsto_id.mono_left (nhdsWithin_le_nhds (a := (0:ℝ)) (s := Ioi 0))).mul ((tendsto_const_nhds (x := drift v r)).add (change_small v))

open Polynomial in
theorem change_ne (active : ∃ a, v (q.a a) ≠ 1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), change v q t ≠ 0 := by
  obtain ⟨a,ha⟩ := active
  let P : ℝ[X] := ∑ b, C (Real.log (v (q.a b))) * X ^ index b
  have ne : P ≠ 0 := by
    have coeff : P.coeff (index a) = Real.log (v (q.a a)) := by
      unfold P
      rw [finset_sum_coeff,Finset.sum_eq_single a]
      · rw [coeff_C_mul_X_pow,if_pos rfl]
      · intro b _ h
        have bad : index a ≠ index b := by
          intro e
          exact h ((Fintype.equivFin A).injective (Fin.ext (Nat.succ.inj e))).symm
        rw [coeff_C_mul_X_pow,if_neg bad]
      · simp
    intro e
    have p := v.pos (norm_pos_iff.mp (q.size a).1)
    rw [e,coeff_zero] at coeff
    exact ha (Real.log_injOn_pos p (by norm_num) (coeff.symm.trans Real.log_one.symm))
  have fin : Set.Finite ({x | IsRoot P x} \ {0}) := (Polynomial.finite_setOf_isRoot ne).diff
  have openSet := fin.isClosed.isOpen_compl
  have here : (0:ℝ) ∈ ({x | IsRoot P x} \ {0})ᶜ := fun z => z.2 rfl
  filter_upwards [mem_nhdsWithin_of_mem_nhds (openSet.mem_nhds here),self_mem_nhdsWithin] with t h ht
  intro e
  apply h
  refine ⟨?_,ne_of_gt ht⟩
  simpa [P,IsRoot,eval_finset_sum,change] using e

theorem orientation (active : ∃ a, v (q.a a) ≠ 1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),
      (drift v r ≤ 0 ∧ bias v r t < 0) ∨ (0 ≤ drift v r ∧ 0 < bias v r t) := by
  rcases lt_trichotomy (drift v r) 0 with lo|eq|hi
  · filter_upwards [(change_small v (q := q)).eventually (gt_mem_nhds (neg_pos.mpr lo)),
      self_mem_nhdsWithin] with t small ht
    exact Or.inl ⟨lo.le,by rw [bias_value]; exact mul_neg_of_pos_of_neg ht (by linarith)⟩
  · filter_upwards [change_ne v active,self_mem_nhdsWithin] with t nz ht
    rw [bias_value,eq,zero_add]
    rcases lt_or_gt_of_ne (mul_ne_zero (ne_of_gt (show 0 < t from ht)) nz) with h|h
    · exact Or.inl ⟨le_rfl,h⟩
    exact Or.inr ⟨le_rfl,h⟩
  filter_upwards [(change_small v (q := q)).eventually (lt_mem_nhds (neg_neg_of_pos hi)),
    self_mem_nhdsWithin] with t small ht
  exact Or.inr ⟨hi.le,by rw [bias_value]; exact mul_pos ht (by linarith)⟩

end Series

end CutOverlaps.History.Sets.Guard
