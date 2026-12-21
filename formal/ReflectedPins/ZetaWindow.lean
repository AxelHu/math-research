import ReflectedPins.Zeta

/-! Every cumulative discrepancy is paid for by the envelope on exactly the half-length interval. -/

noncomputable section
open Finset Real
open scoped Classical

namespace ReflectedPins

open Shear

namespace Rows

variable {n p b u v a j N K : ℕ} {q E δ ε T : ℝ} (R : Rows n p q E)

def delta (b N : ℕ) := seg (R.c b) 0 N-seg R.α 0 N

theorem delta_extend (hb : b ∈ R.S) (h : N ≤ j) (hj : j ≤ b) :
    R.delta b N ≤ R.delta b j + E := by
  have he : (∑ k ∈ Ico N j, (R.α k-R.c b k)) ≤ E := by
    apply le_trans _ (R.cost_prefix hb hj)
    apply le_trans (sum_le_sum fun k _ => le_max_left (R.α k-R.c b k) 0)
    exact sum_le_sum_of_subset_of_nonneg (fun _ hk => mem_range.mpr (mem_Ico.mp hk).2)
      (fun _ _ _ => le_max_right _ _)
  rw [sum_sub_distrib,sum_Ico_eq_sub _ h,sum_Ico_eq_sub _ h] at he
  unfold delta seg
  simp only [zero_add]
  linarith only [he]

theorem delta_account (hb : b ∈ R.S) (h : N ≤ b) :
    R.delta b N + R.early b ≤ R.z b+2*E := by
  have hh : R.delta b b ≤ ∑ k ∈ range b, R.credit b k := by
    unfold delta seg
    simp only [zero_add]
    rw [←sum_sub_distrib]
    exact sum_le_sum (fun _ _ => le_max_left _ _)
  unfold early
  linarith only [hh,R.delta_extend hb h le_rfl,R.account hb]

theorem delta_past (hp : 0 ≤ rate p q) (hb : b ∈ R.S) (h : N ≤ b) (hv : 2*v+N ≤ 2*b) :
    R.delta b N ≤ R.z b-R.z v+3*E := by
  rcases le_total b (2*v) with he|he
  · have hv' : v ≤ b := by omega
    have hh : 2*(b-v) ≤ b := by omega
    have ha := R.delta_extend (N:=N) hb (by omega : N ≤ 2*(b-v)) hh
    have hc := R.count_ceiling hv'
    have hi := R.input (2*(b-v)) (by have := R.stop b hb;omega)
    rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hv'] at hc hi
    unfold delta seg at ha
    unfold seg at hc
    simp only [zero_add] at ha hc
    have hq := mul_nonneg hp (sub_nonneg.mpr (Nat.cast_le.mpr hv' : (v:ℝ) ≤ b))
    unfold rate at hq
    unfold z delta seg
    simp only [zero_add]
    linarith only [ha,hc,hi,hq,R.pos]
  · have hu := R.entry (he.trans (Nat.le_of_succ_le (R.support_limit hb)))
    have hh := R.early_mono he
    have hl := R.delta_account hb h
    unfold early at hh hl
    linarith only [hu,hh,hl,mul_nonneg hp (Nat.cast_nonneg (α:=ℝ) v)]

theorem delta_paid (hp : 0 ≤ rate p q) (hb : b ∈ R.S) (h : N ≤ b)
    (ha : a ≤ b) (hs : N ≤ 2*a) :
    R.delta b N ≤ R.top b-R.top (b-a)+3*E := by
  obtain ⟨v,hv,he⟩ := R.top_mem (b-a)
  rw [he,past]
  split
  · linarith only [R.delta_past hp hb h (show 2*v+N ≤ 2*b by omega),R.top_ge hb]
  · linarith only [R.delta_account hb h,R.early_nn b,R.top_ge hb,R.pos]

theorem pay_centres (hb : b ∈ R.S) :
    (∑ u ∈ R.S.filter (· < b), R.c b u) ≤ R.top b+E := by
  have hh : (∑ u ∈ R.S.filter (· < b), R.c b u) ≤
      ∑ u ∈ R.S.filter (· < b), (R.credit b u+R.spare u) := by
    apply sum_le_sum
    intro u hu
    unfold spare
    rw [R.active_zero _ (mem_filter.mp hu).1]
    linarith only [show R.c b u-R.α u ≤ R.credit b u from le_max_left _ _]
  have hu := sum_le_sum_of_subset_of_nonneg
    (show R.S.filter (· < b) ⊆ range b from fun u h => mem_range.mpr (mem_filter.mp h).2)
    (fun i _ _ => show 0 ≤ R.credit b i+R.spare i from
      add_nonneg (le_max_right _ _) (R.spare_nn _))
  rw [sum_add_distrib,sum_add_distrib] at hu
  rw [sum_add_distrib] at hh
  linarith only [hh,hu,R.account hb,R.top_ge hb]

end Rows

end ReflectedPins
