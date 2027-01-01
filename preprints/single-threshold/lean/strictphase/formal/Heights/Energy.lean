import Heights.Addresses

/-! # All projected cylinder energies from one occupation bound -/

noncomputable section
open Filter Real Set MeasureTheory
open scoped Classical BigOperators ENNReal NNReal Topology
namespace Heights
open FlagRecovery.Barrier

section Discount

variable {S I : Type*} [Fintype I] {P : Chain S I}
    {H M : S → ℝ} {D J L U : ℝ} {s : S}
variable {b : ℕ} {v : ℝ} (w : Walk P H M D J)

def fuel (P : Chain S I) (H M : S → ℝ) (D L : ℝ) (s : S) :=
  exp (-lift H L s) * V P H M D L s ^ 2

include w

lemma quarter (hs : 0 < lift H L s) :
    V P H M D L s ≤ (4+2*D+J) * exp (lift H L s / 4) := by
  have hn := one_le_exp_iff.mpr (by positivity : 0 ≤ lift H L s / 4)
  have hh : 0 ≤ 2*D+J := by linarith only [w.D0,w.J0]
  have ht := mul_le_mul_of_nonneg_left hn hh
  linarith only [(abs_le.mp (near w hs)).2,ht,add_one_le_exp (lift H L s / 4)]

lemma discounted (hs : 0 < lift H L s) :
    fuel P H M D L s ≤ (4+2*D+J)^2 * Walk.dec (lift H L) (1/2) s := by
  have hh := pow_le_pow_left₀ (positive w L s) (quarter w hs) 2
  refine (mul_le_mul_of_nonneg_left hh (exp_pos _).le).trans_eq ?_
  rw [mul_pow,← exp_nat_mul,mul_left_comm,← exp_add]
  unfold Walk.dec
  congr 2
  push_cast
  ring

def fund (b : ℕ) (D J v : ℝ) := (4+2*D+J)^2 * (4 * Walk.budget b D J v)

theorem paid
    (var : ∀ s, v ≤ P.atTime (fun t ↦ (M t - M s)^2) b s) (hv : 0 < v)
    (hs : 0 < lift H L s) (n : ℕ) :
    P.killed (lift H L) (fuel P H M D L) n s ≤ fund b D J v := by
  have h := P.killed_mono (lift H L) (fun t ht ↦ discounted w ht) n s
  rw [P.killed_smul] at h
  apply h.trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have hh := (lifted w L).occupation (b := b) (by
    intro x
    rw [block_lift]
    exact var x) hv (by norm_num : (0:ℝ) < 1/2) (by norm_num) n s hs
  linarith only [hh]

end Discount

section Cylinders

open RowWalk Address
variable {S I : Type*} [Fintype I] {P : Chain S I}
    {H M : S → ℝ} {D J L U : ℝ} {s : S}
variable [MeasurableSpace I] [MeasurableSingletonClass I]
    {B : S → Measure (ℕ → I)} {n : ℕ}

def scale (P : Chain S I) (H : S → ℝ) (s : S) (i : I) :=
  P.p s i * exp (H (P.move s i) - H s)

def jac (P : Chain S I) (H : S → ℝ) : {n : ℕ} → S → Word I n → ℝ
  | 0, _, _ => 1
  | n+1, s, v => scale P H s (v 0) * jac P H (n := n) (P.move s (v 0)) (fun k ↦ v k.succ)

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
lemma jac_cons (P : Chain S I) (H : S → ℝ) (s : S) (i : I) (v : Word I n) :
    jac P H (n := n+1) s (Fin.cons i v) = scale P H s i * jac P H (P.move s i) v := by
  simp only [jac,Fin.cons_zero,Fin.cons_succ]

def squares (P : Chain S I) (H : S → ℝ) (B : S → Measure (ℕ → I))
    (n : ℕ) (s : S) :=
  ∑ v : Word I n, (B s).real (box v) ^ 2 / jac P H s v

def weighted (P : Chain S I) (H : S → ℝ) (B : S → Measure (ℕ → I))
    (L : ℝ) (n : ℕ) (s : S) :=
  exp (-lift H L s) * squares P H B n s

omit [MeasurableSingletonClass I] in
lemma base (R : Law P H M D L B) (s : S) :
    weighted P H B L 0 s = fuel P H M D L s := by
  rw [weighted,squares,Fintype.sum_unique,start R,jac,div_one]
  rfl

lemma next_ratio {a b m p L x y : ℝ} (ha : a = p*b) :
    exp (-(x+L)) * (a^2 / (p*exp (y-x)*m)) =
      p * (exp (-(y+L)) * (b^2/m)) := by
  by_cases hp : p = 0
  · simp [ha,hp]
  rw [ha,← div_div,← mul_div_assoc,show exp (-(x+L))*((p*b)^2 / (p*exp (y-x))) =
      p * exp (-(y+L)) * b^2 by
    rw [← mul_div_assoc,div_eq_iff (mul_ne_zero hp (exp_pos _).ne')]
    have he : exp (-(y+L)) * exp (y-x) = exp (-(x+L)) := by rw [← exp_add]; congr 1; ring
    rw [← he]
    ring]
  ring

lemma advance (R : Law P H M D L B) (hs : 0 < lift H L s) (n : ℕ) :
    weighted P H B L (n+1) s = P.step (weighted P H B L n) s := by
  unfold weighted squares Chain.step
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) ↦ I)).sum_comp,Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  change exp (-lift H L s) * ((B s).real (box (n := n+1) (Fin.cons i v))^2 /
    jac P H (n := n+1) s (Fin.cons i v)) = _
  rw [jac_cons]
  exact next_ratio (enter R hs i v)

end Cylinders

section Energy

open RowWalk Address
variable {S I : Type*} [Fintype I] {P : Chain S I}
    {H M : S → ℝ} {D J L U : ℝ} {s : S}
variable [MeasurableSpace I] [MeasurableSingletonClass I]
    {B : S → Measure (ℕ → I)} {n : ℕ}
variable (w : Walk P H M D J) (R : Law P H M D L B) {b : ℕ} {v : ℝ}

omit [MeasurableSpace I] [MeasurableSingletonClass I] in
lemma jac_nn (P : Chain S I) (H : S → ℝ) (s : S) (v : Word I n) :
    0 ≤ jac P H s v := by
  induction n generalizing s with
  | zero => exact zero_le_one
  | succ n ih =>
    rw [jac,scale]
    exact mul_nonneg (mul_nonneg (P.nonneg _ _) (exp_pos _).le) (ih _ _)

omit [MeasurableSingletonClass I] in
lemma sq_nn (P : Chain S I) (H : S → ℝ) (B : S → Measure (ℕ → I)) (n : ℕ) (s : S) :
    0 ≤ squares P H B n s := Finset.sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (jac_nn _ _ _ _)

include w R

lemma occupation (s : S) (N : ℕ) :
    ∑ n ∈ Finset.range N, weighted P H B L n s =
      P.killed (lift H L) (fuel P H M D L) N s := by
  induction N generalizing s with
  | zero => rw [Finset.range_zero,Finset.sum_empty,Chain.killed]
  | succ n ih =>
    by_cases hs : 0 < lift H L s
    · simp only [Chain.killed,if_pos hs]
      rw [Finset.sum_range_succ',base R,add_comm]
      congr 1
      simp only [advance R hs,Chain.step,← ih,Finset.mul_sum]
      exact Finset.sum_comm
    simp only [Chain.killed,if_neg hs]
    apply Finset.sum_eq_zero
    intro k _
    rw [weighted,squares,null R w (le_of_not_gt hs)]
    simp [Measure.real]

theorem partial_energy
    (var : ∀ s, v ≤ P.atTime (fun t ↦ (M t - M s)^2) b s) (hv : 0 < v)
    (hs : 0 < lift H L s) (N : ℕ) :
    ∑ n ∈ Finset.range N, squares P H B n s ≤ exp (lift H L s) * fund b D J v := by
  have hh := (occupation w R s N).trans_le (paid w var hv hs N)
  unfold weighted at hh
  rw [← Finset.mul_sum,exp_neg,inv_mul_le_iff₀ (exp_pos _)] at hh
  exact hh

theorem energy
    (var : ∀ s, v ≤ P.atTime (fun t ↦ (M t - M s)^2) b s) (hv : 0 < v)
    (hs : 0 < lift H L s) :
    Summable (fun n ↦ squares P H B n s) ∧
      ∑' n, squares P H B n s ≤ exp (lift H L s) * fund b D J v := by
  have h := partial_energy w R var hv hs
  have ht := summable_of_sum_range_le (fun n ↦ sq_nn P H B n s) h
  exact ⟨ht,le_of_tendsto ht.hasSum.tendsto_sum_nat (Eventually.of_forall h)⟩

end Energy

end Heights
end
