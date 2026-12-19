import PeakFlat.TransitWalks
import PeakFlat.SignedReturnPrimitivity
import Mathlib.GroupTheory.OrderOfElement

/-! From the signed action of the finite permutation labels and a
unit signed return word to primitivity of the actual transit kernel. -/
noncomputable section
namespace PeakFlat.LabeledRenewalPrimitivity
open PeakFlat.PositiveMarkovPowers PeakFlat.SignedReturnPrimitivity
  PeakFlat.TransitMarkovKernel PeakFlat.TransitWalks
variable {I K S : Type*}

theorem signed_append {P : S→S→ℝ} {m n : ℤ} {i j k : S}
    (h : Signed P m i j) (g : Signed P n j k) : Signed P (m+n) i k := by
  induction g with
  | zero => simpa only [add_zero] using h
  | fwd _ e ih =>
      rw [←add_assoc]
      exact Signed.fwd (ih h) e
  | bwd _ e ih =>
      rw [←add_sub_assoc]
      exact Signed.bwd (ih h) e

theorem Walk.toSigned {P : S→S→ℝ} {n : ℕ} {i j : S}
    (h : Walk P n i j) : Signed P n i j := by
  induction h with
  | zero i => exact Signed.zero i
  | @cons n i j k h _ ih =>
      have e : Signed P 1 i j := Signed.fwd (Signed.zero i) h
      simpa only [Nat.cast_add,Nat.cast_one,add_comm] using signed_append e ih

theorem Walk.toSignedReverse {P : S→S→ℝ} {n : ℕ} {i j : S}
    (h : Walk P n i j) : Signed P (-(n:ℤ)) j i := by
  induction h with
  | zero i => simpa only [Nat.cast_zero,neg_zero] using Signed.zero (P:=P) i
  | @cons n i j k h _ ih =>
      simpa only [Nat.cast_add,Nat.cast_one,neg_add',sub_eq_add_neg] using Signed.bwd ih h

def wordEnd (R : I→Equiv.Perm K) : List (I⊕I)→K→K
  | [], k => k
  | .inl i::w,k => wordEnd R w (R i k)
  | .inr i::w,k => wordEnd R w ((R i).symm k)

def wordClock (d : I→ℕ) : List (I⊕I)→ℤ
  | [] => 0
  | .inl i::w => (d i:ℤ)+wordClock d w
  | .inr i::w => -(d i:ℤ)+wordClock d w

variable [Fintype I] [Fintype K]

omit [Fintype K] in
theorem word_signed_walk (d : I→ℕ) (R : I→Equiv.Perm K) (p : I→ℝ)
    (hp : ∀ i,0<p i) (hd : ∀ i,0<d i) (w : List (I⊕I)) (k : K) :
    Signed (kernel d R p) (wordClock d w) (Sum.inl k) (Sum.inl (wordEnd R w k)) := by
  induction w generalizing k with
  | nil => exact Signed.zero _
  | cons i w ih =>
      cases i with
      | inl i => exact signed_append (Walk.toSigned (letter_base_walk d R p hp hd i k)) (ih _)
      | inr i =>
          have H := Walk.toSignedReverse (letter_base_walk d R p hp hd i ((R i).symm k))
          rw [Equiv.apply_symm_apply] at H
          exact signed_append H (ih _)

omit [Fintype K] in
theorem repeat_letter_walk (d : I→ℕ) (R : I→Equiv.Perm K) (p : I→ℝ)
    (hp : ∀ i,0<p i) (hd : ∀ i,0<d i) (i : I) (r : ℕ) (k : K) :
    Walk (kernel d R p) (r*d i) (Sum.inl k) (Sum.inl (((R i)^r) k)) := by
  induction r with
  | zero => simpa using Walk.zero (P:=kernel d R p) (Sum.inl k)
  | succ r ih =>
      rw [Nat.succ_mul,pow_succ',Equiv.Perm.mul_apply]
      exact ih.append (letter_base_walk d R p hp hd i _)

private theorem perm_inverse_positive_power (g : Equiv.Perm K) :
    g^(orderOf g-1)=g⁻¹ := by
  have H : g^(orderOf g-1)*g=1 := by
    rw [←pow_succ,Nat.sub_add_cancel (Nat.succ_le_of_lt (orderOf_pos g)),pow_orderOf_eq_one]
  calc
    _ = g^(orderOf g-1)*(g*g⁻¹) := by rw [mul_inv_cancel,mul_one]
    _ = g⁻¹ := by rw [←mul_assoc,H,one_mul]

theorem word_positive_walk (d : I→ℕ) (R : I→Equiv.Perm K) (p : I→ℝ)
    (hp : ∀ i,0<p i) (hd : ∀ i,0<d i) (w : List (I⊕I)) (k : K) :
    ∃ n, Walk (kernel d R p) n (Sum.inl k) (Sum.inl (wordEnd R w k)) := by
  induction w generalizing k with
  | nil => exact ⟨0,Walk.zero _⟩
  | cons i w ih =>
      cases i with
      | inl i =>
          obtain ⟨n,H⟩ := ih (R i k)
          exact ⟨_,(letter_base_walk d R p hp hd i k).append H⟩
      | inr i =>
          obtain ⟨n,H⟩ := ih ((R i).symm k)
          have h := repeat_letter_walk d R p hp hd i (orderOf (R i)-1) k
          rw [perm_inverse_positive_power] at h
          exact ⟨_,h.append H⟩

theorem actual_transit_kernel_positive_power (d : I→ℕ) (R : I→Equiv.Perm K)
    (p : I→ℝ) (hp : ∀ i,0<p i) (hd : ∀ i,0<d i)
    (a : K) (ht : ∀ i j,∃ w,wordEnd R w i=j)
    (w : List (I⊕I)) (hEnd : wordEnd R w a=a) (hClock : wordClock d w=1) :
    ∃ D : ℕ,0<D ∧ ∀ n≥D,∀ i j,0<power (kernel d R p) n i j := by
  have hr (i j : K) : ∃ n,Walk (kernel d R p) n (Sum.inl i) (Sum.inl j) := by
    obtain ⟨path,he⟩ := ht i j
    simpa only [he] using word_positive_walk d R p hp hd path i
  have hu (s : State K d) : ∃ n,Walk (kernel d R p) n s (Sum.inl a) := by
    obtain i|⟨i,k,t⟩ := s
    · exact hr i a
    · obtain ⟨n,H⟩ := hr (R i k) a
      exact ⟨_,(transit_to_base d R p i k t).append H⟩
  have hv (s : State K d) : ∃ n,Walk (kernel d R p) n (Sum.inl a) s := by
    obtain i|⟨i,k,t⟩ := s
    · exact hr a i
    · obtain ⟨n,H⟩ := hr a k
      exact ⟨_,H.append (base_to_transit d R p hp i k t)⟩
  choose u hU using hu
  choose v hV using hv
  apply positive_power_of_signed_unit (kernel d R p) (kernel_nonneg _ _ _ (fun i=>(hp i).le))
    (Sum.inl a) u v hU hV
  simpa only [hEnd,hClock] using word_signed_walk d R p hp hd w a

#print axioms actual_transit_kernel_positive_power
end PeakFlat.LabeledRenewalPrimitivity
