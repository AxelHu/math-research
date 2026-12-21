import ReflectedPins.Rows

/-! The finite ledger separates transferable credit from the unused incoming information. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins


namespace Rows

variable {n b v k : ℕ} {p q E : ℝ} (R : Rows n p q E)

theorem cost_prefix (hb : b ∈ R.S) (hk : k ≤ b) :
    (∑ i ∈ range k, R.defect b i) ≤ E :=
  (sum_le_sum_of_subset_of_nonneg (range_mono hk)
    (fun _ _ _ => le_max_right _ _)).trans (R.row b hb)

theorem triangle (hb : b ∈ R.S) (hk : k ≤ b) :
    R.A k+R.X (2*b)-R.X (2*b-k) ≤ p*k+E := by
  have hh (i : ℕ) (_ : i ∈ range k) : R.α i+R.x (2*b-i) ≤ p+R.defect b i := by
    have h : R.α i-R.cap (2*b-i) ≤ R.defect b i := le_max_left _ _
    linarith only [h,R.rank (2*b-i)]
  have he := sum_le_sum hh
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at he
  unfold A X
  linarith only [R.cost_prefix hb hk,he,reverse_cut (m:=2*b) (k:=k) R.x (by omega)]

theorem near (hb : b ∈ R.S) (hv : v ≤ b) (h : b ≤ 2*v) :
    R.z v+rate p q*((b:ℝ)-v) ≤ R.z b+2*E := by
  let j := 2*(b-v)
  have hj : j ≤ b := by unfold j;omega
  have hh := R.triangle hb hj
  have hi : q*j ≤ R.A j+E := R.input j (hj.trans (Nat.le_of_succ_le (R.support_limit hb)))
  have he : (j:ℝ) = 2*((b:ℝ)-v) := by unfold j;rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hv]
  rw [show 2*b-j = 2*v by unfold j;omega,he] at hh
  rw [he] at hi
  unfold z rate
  linarith only [hh,hi]

theorem entry (hv : 2*v ≤ n) :
    R.z v+rate p q*v ≤ (∑ i ∈ range (2*v), R.spare i)+E := by
  have hi := R.input _ hv
  rw [Nat.cast_mul,Nat.cast_ofNat] at hi
  unfold z rate spare
  rw [sum_sub_distrib,R.sum_zero_shift]
  linarith only [hi,R.spatial (2*v)]

theorem account (hb : b ∈ R.S) :
    (∑ i ∈ range b, R.credit b i)+(∑ i ∈ range b, R.spare i) ≤ R.z b+E := by
  have h (i : ℕ) (_ : i ∈ range b) :
      R.credit b i+R.spare i+R.x i+R.x (2*b-i) ≤ p+R.defect b i := by
    have h₁ : R.x (2*b-i)+R.c b i ≤ p := R.rank _
    unfold credit spare defect
    rcases le_total (R.c b i) (R.α i) with h'|h'
    · rw [max_eq_right (sub_nonpos.mpr h'),max_eq_left (sub_nonneg.mpr h')]
      linarith only [h₁]
    · rw [max_eq_left (sub_nonneg.mpr h'),max_eq_right (sub_nonpos.mpr h')]
      linarith only [h₁]
  have he := sum_le_sum h
  simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at he
  have hh : R.X (2*b) = (∑ i ∈ range b, R.x i)+∑ j ∈ range b, R.x (2*b-j) := by
    have hs : R.X (2*b) = R.X (2*b-b)+∑ j ∈ range b, R.x (2*b-j) :=
      reverse_cut _ (by omega)
    rwa [show 2*b-b=b by omega,R.sum_zero_shift b,R.active_zero b hb,add_zero] at hs
  unfold z
  linarith only [he,hh,R.cost_prefix hb le_rfl]

theorem z_lower (hb : b ∈ R.S) : -E ≤ R.z b := by
  have h : 0 ≤ ∑ i ∈ range b, R.credit b i := sum_nonneg fun _ _ => le_max_right _ _
  have h' : 0 ≤ ∑ i ∈ range b, R.spare i := sum_nonneg fun _ _ => R.spare_nn _
  linarith only [R.account hb,h,h']

end Rows

end ReflectedPins
