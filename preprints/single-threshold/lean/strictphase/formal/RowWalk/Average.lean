import IrreducibleProjection
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Finite words, uniform powers and iteration of one block -/

noncomputable section
open Filter Real Set
open scoped Classical BigOperators ENNReal NNReal Topology
namespace RowWalk
open Matrix

section Words

open MeasureTheory FlagRecovery.Barrier
variable {L : Type*} [Fintype L] [MeasurableSpace L]
    {p : Measure L} [IsProbabilityMeasure p] {n : ℕ}

abbrev Word (L : Type*) (n : ℕ) := Fin n → L

def weight (p : Measure L) (w : Word L n) :=
  ∏ j, p.real {w j}

def mean (p : Measure L) (f : Word L n → ℝ) := ∑ w, weight p w * f w

omit [Fintype L] in
lemma weight_nn (p : Measure L) (w : Word L n) : 0 ≤ weight p w :=
  Finset.prod_nonneg fun _ _ ↦ measureReal_nonneg

omit [Fintype L] in
lemma weight_cons (p : Measure L) (i : L) (w : Word L n) :
    weight p (n := n+1) (Fin.cons i w) = p.real {i} * weight p w := by
  rw [weight,Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,weight]

lemma mean_cons (p : Measure L) (f : Word L (n+1) → ℝ) :
    mean p f = ∑ i, p.real {i} * mean p (fun w : Word L n ↦ f (Fin.cons i w)) := by
  unfold mean
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) ↦ L)).sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  change weight p (n := n+1) (Fin.cons i w) * f (Fin.cons i w) = _
  rw [weight_cons,mul_assoc]

lemma mean_empty (p : Measure L) (f : Word L 0 → ℝ) : mean p f = f (fun j ↦ Fin.elim0 j) := by
  unfold mean
  rw [Fintype.sum_unique]
  simp [weight,Subsingleton.elim (default : Word L 0) (fun j ↦ Fin.elim0 j)]

lemma mean_const [MeasurableSingletonClass L] (p : Measure L) [IsProbabilityMeasure p] (n : ℕ) (r : ℝ) :
    mean p (fun _ : Word L n ↦ r) = r := by
  induction n with
  | zero => exact mean_empty _ _
  | succ n ih =>
    rw [mean_cons]
    simp only [ih,← Finset.sum_mul,Address.sum_weights p,one_mul]

lemma mean_le {f g : Word L n → ℝ} (p : Measure L) (h : ∀ w, f w ≤ g w) :
    mean p f ≤ mean p g :=
  Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left (h w) (weight_nn _ _)

lemma mean_add (p : Measure L) (f g : Word L n → ℝ) :
    mean p (fun w ↦ f w + g w) = mean p f + mean p g := by
  simp only [mean,mul_add,Finset.sum_add_distrib]

lemma mean_sub (p : Measure L) (f g : Word L n → ℝ) :
    mean p (fun w ↦ f w - g w) = mean p f - mean p g := by
  simp only [mean,mul_sub,Finset.sum_sub_distrib]

lemma mean_mul (p : Measure L) (r : ℝ) (f : Word L n → ℝ) :
    mean p (fun w ↦ r * f w) = r * mean p f := by
  rw [mean,mean,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_left_comm _ _ _

lemma mean_right (p : Measure L) (f : Word L n → ℝ) (r : ℝ) :
    mean p (fun w ↦ f w * r) = mean p f * r := by
  simp only [mean,Finset.sum_mul,mul_assoc]

lemma abs_mean (p : Measure L) (f : Word L n → ℝ) :
    |mean p f| ≤ mean p (fun w ↦ |f w|) := by
  unfold mean
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  exact le_of_eq (Finset.sum_congr rfl fun w _ ↦ by rw [abs_mul,abs_of_nonneg (weight_nn _ _)])

variable {S : Type*}

def travel (step : S → L → S) : {n : ℕ} → Word L n → S → S
  | 0, _, s => s
  | n+1, w, s => travel step (n := n) (Fin.tail w) (step s (w 0))

omit [Fintype L] [MeasurableSpace L] in
lemma travel_cons (step : S → L → S) (i : L) (w : Word L n) (s : S) :
    travel step (n := n+1) (Fin.cons i w) s = travel step w (step s i) := by
  simp only [travel,Fin.cons_zero,Fin.tail_cons]

theorem expect {P : Chain S L} (p : Measure L) (hp : ∀ s i, P.p s i = p.real {i})
    (f : S → ℝ) (n : ℕ) (s : S) :
    P.atTime f n s = mean p (fun w : Word L n ↦ f (travel P.move w s)) := by
  induction n generalizing s with
  | zero => rw [mean_empty]; rfl
  | succ n ih =>
    rw [Chain.time_succ,Chain.step,mean_cons]
    apply Finset.sum_congr rfl
    intro i _
    simp only [hp,ih,travel_cons]

end Words

section SmallPower

open MeasureTheory FlagRecovery.Barrier
variable {L : Type*} [Fintype L] [MeasurableSpace L] [MeasurableSingletonClass L]
    {p : Measure L} [IsProbabilityMeasure p] {n : ℕ}
    {ε H : ℝ}

theorem quadratic {x : ℝ} (hx : |x| ≤ 1) : Real.exp x ≤ 1+x+x^2 := by
  linarith only [(abs_le.mp (Real.abs_exp_sub_one_sub_id_le hx)).2]

/-- Both the exponent and the contraction factor can be chosen
before specifying the function of the sampled word. -/
theorem small_power (p : Measure L) [IsProbabilityMeasure p] (n : ℕ)
    (he : 0 < ε) (hh : 0 < H) :
    ∃ α q : ℝ, 0 < α ∧ α ≤ 1 ∧ 0 < q ∧ q < 1 ∧
    ∀ f : Word L n → ℝ, (∀ w, |f w| ≤ H) → mean p f ≤ -ε →
      mean p (fun w ↦ Real.exp (α * f w)) ≤ q := by
  let α := min (min (1:ℝ) (1/H)) (min (1/ε) (ε/(2*H^2)))
  have ha : 0 < α := by unfold α; positivity
  have h₁ : α ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : α * H ≤ 1 :=
    (le_div_iff₀ hh).mp ((min_le_left _ _).trans (min_le_right _ _))
  have h₃ : α * ε ≤ 1 :=
    (le_div_iff₀ he).mp ((min_le_right _ _).trans (min_le_left _ _))
  have h₄ : α * (2*H^2) ≤ ε :=
    (le_div_iff₀ (by positivity : 0 < 2*H^2)).mp
      ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨α,1 - α * ε/2,ha,h₁,by linarith,by nlinarith,?_⟩
  intro f h hmean
  have point (w) : Real.exp (α * f w) ≤ 1 + α * f w + (α*H)^2 := by
    have ht : |α * f w| ≤ α * H := by
      rw [abs_mul,abs_of_pos ha]
      exact mul_le_mul_of_nonneg_left (h w) ha.le
    apply (quadratic (ht.trans h₂)).trans
    rw [← sq_abs (α * f w)]
    exact add_le_add le_rfl (pow_le_pow_left₀ (abs_nonneg _) ht _)
  apply (mean_le p point).trans
  rw [mean_add,mean_add,mean_const,mean_mul,mean_const]
  nlinarith only [mul_le_mul_of_nonneg_left hmean ha.le,
    mul_le_mul_of_nonneg_left h₄ ha.le]

lemma weaker_power {x α : ℝ} (h : 0 ≤ x) (hu : x ≤ 1) (ha : α ≤ 1) : x ≤ x^α := by
  rcases h.eq_or_lt with he|hp
  · rw [← he]
    exact Real.rpow_nonneg (by norm_num) _
  simpa using Real.rpow_le_rpow_of_exponent_ge hp hu ha

end SmallPower

section Iterate

open FlagRecovery.Barrier
variable {L S : Type*} [Fintype L]
    {P : Chain S L} {f : S → ℝ} {q K : ℝ} {n : ℕ}

lemma add_time (P : Chain S L) (f : S → ℝ) (k n : ℕ) :
    P.atTime f (k+n) = P.atTime (P.atTime f n) k := by
  induction k with
  | zero => simp only [zero_add,Chain.time_zero]
  | succ k ih =>
    rw [Nat.succ_add,Chain.time_succ,Chain.time_succ _ (P.atTime f n),ih]

lemma monotone_time (P : Chain S L) {g : S → ℝ} (h : ∀ s, f s ≤ g s)
    (k : ℕ) (s : S) : P.atTime f k s ≤ P.atTime g k s := by
  induction k generalizing s with
  | zero => exact h s
  | succ k ih => exact P.step_mono fun _ ↦ ih _

def decay (K q : ℝ) (n j : ℕ) := K * q^(j/n)

theorem decay_shift (K q : ℝ) (hn : 0 < n) (j : ℕ) :
    decay K q n (n+j) = q * decay K q n j := by
  rw [decay,decay,Nat.add_comm n,Nat.add_div_right _ hn,pow_succ]
  ring

theorem decay_nn (hK : 0 ≤ K) (hq : 0 ≤ q) (n j : ℕ) : 0 ≤ decay K q n j :=
  mul_nonneg hK (pow_nonneg hq _)

theorem decay_summable (hK : 0 ≤ K) (hq : 0 ≤ q) (hu : q < 1)
    (hn : 0 < n) : Summable (decay K q n) := by
  let e := decay K q n
  refine summable_of_sum_range_le (decay_nn hK hq n)
    (c := (∑ j ∈ Finset.range n, e j) / (1-q)) fun k ↦ ?_
  have h := Finset.sum_range_add e n k
  rw [Nat.add_comm n k,Finset.sum_range_add e k n] at h
  have hs : ∑ j ∈ Finset.range k, e (n+j) = q * ∑ j ∈ Finset.range k, e j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ decay_shift _ _ hn j
  have hh : 0 ≤ ∑ j ∈ Finset.range n, e (k+j) :=
    Finset.sum_nonneg fun j _ ↦ decay_nn hK hq n _
  apply (le_div_iff₀ (sub_pos.mpr hu)).mpr
  change (∑ j ∈ Finset.range k, e j) * (1-q) ≤ _
  linarith

theorem iterate_blocks (hq : 0 ≤ q) (hn : 0 < n)
    (block : ∀ s, P.atTime f n s ≤ q * f s)
    (short : ∀ j < n, ∀ s, P.atTime f j s ≤ K * f s)
    (j : ℕ) (s : S) : P.atTime f j s ≤ decay K q n j * f s := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hj : j < n
    · rw [decay,Nat.div_eq_of_lt hj,pow_zero,mul_one]
      exact short j hj s
    set k := j - n
    have hk : k < j := by omega
    have he : j = n + k := by omega
    calc
      _ = P.atTime (P.atTime f n) k s := by
        rw [he, Nat.add_comm n k,add_time]
      _ ≤ P.atTime (fun t ↦ q * f t) k s := monotone_time P block k s
      _ = q * P.atTime f k s := by rw [Chain.time_smul]
      _ ≤ q * (decay K q n k * f s) := mul_le_mul_of_nonneg_left (ih k hk) hq
      _ = _ := by rw [he,decay_shift _ _ hn, mul_assoc]

end Iterate

end RowWalk
end
