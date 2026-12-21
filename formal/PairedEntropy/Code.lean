import PairedEntropy.Information

/-! A finite entropy code may charge zero to labels outside the observed support. -/

noncomputable section
open Finset SpreadProjections PinnedProfiles Real
open scoped Classical

namespace PairedEntropy


variable {I : Type*} [Fintype I] (ν : Law I)

/-- A cost in nats and a nonnegative comparator. Only the support of ν
has to satisfy the lower bound on comparator weights. -/
theorem relative_code (w c : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hc : ∀ i, 0 < ν.w i → exp (-c i) ≤ w i) :
    ν.ev (fun i => -log (ν.w i)) ≤ ν.ev c + (∑ i, w i) - 1 := by
  have h (i) (_ : i ∈ (univ : Finset I)) :
      ν.w i * -log (ν.w i) ≤ ν.w i * c i + w i - ν.w i := by
    rcases (ν.nonneg i).eq_or_lt with h|h
    · simpa [← h] using hw i
    have hp := exp_pos (-c i)
    have ht := Law.entropy_tangent h.le hp.le (fun _ => hp)
    rw [log_div h.ne' hp.ne',log_exp] at ht
    linarith only [ht,hc i h]
  simpa only [sum_sub_distrib,sum_add_distrib,ν.total,Law.ev] using sum_le_sum h

variable {Ω : Type*} [Fintype Ω]

theorem entropy_code (Q : Law Ω) (f : Ω → I) (w c : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ x, 0 < Q.w x → exp (-c (f x)) ≤ w (f x))
    (hs : ∑ i, w i ≤ 1) :
    entropy Q f ≤ Q.ev (fun x => c (f x)) := by
  have he (i) (hi : 0 < (Q.read f).w i) : exp (-c i) ≤ w i := by
    obtain ⟨x,hx,hp⟩ := Q.positive_atom (fun x => f x = i) hi
    rw [← hx]
    exact hc x hp
  have hh := relative_code (Q.read f) w c hw he
  rw [show entropy Q f = (Q.read f).ev (fun i => -log ((Q.read f).w i)) from
    Q.ev_by_label f (fun i => -log ((Q.read f).w i)),Q.ev_by_label f c]
  exact hh.trans (by unfold Law.ev Law.read; dsimp; linarith)

def size (A : Finset I) := max 1 (A.card:ℝ)

omit [Fintype I] in
theorem one_size (A : Finset I) : 1 ≤ size A := le_max_left _ _

omit [Fintype I] in
theorem size_pos (A : Finset I) : 0 < size A := zero_lt_one.trans_le (one_size A)

omit [Fintype I] in
theorem size_small {A : Finset I} {D : ℝ} (h : 1 ≤ D) (hA : (A.card:ℝ) ≤ D) :
    size A ≤ D := max_le h hA

def allot (A : Finset I) (i : I) : ℝ := if i ∈ A then (size A)⁻¹ else 0

omit [Fintype I] in
theorem allot_nonneg (A : Finset I) (i : I) : 0 ≤ allot A i := by
  unfold allot
  exact ite_nonneg (inv_nonneg.mpr (size_pos A).le) le_rfl

theorem allot_sum (A : Finset I) : ∑ i, allot A i ≤ 1 := by
  unfold allot
  rw [sum_ite_mem,univ_inter,sum_const,nsmul_eq_mul,mul_inv_le_iff₀ (size_pos A),one_mul]
  exact le_max_right _ _

theorem entropy_capacity (Q : Law Ω) (f : Ω → I) (S : Finset I)
    (hs : ∀ x, 0 < Q.w x → f x ∈ S) :
    entropy Q f ≤ log (size S) := by
  have ht (x) (hx : 0 < Q.w x) : exp (-log (size S)) ≤ allot S (f x) := by
    rw [exp_neg,exp_log (size_pos S),allot,if_pos (hs x hx)]
  exact (entropy_code Q f _ (fun _ => log (size S)) (allot_nonneg S) ht (allot_sum S)).trans_eq
    (Q.ev_const _)

end PairedEntropy
