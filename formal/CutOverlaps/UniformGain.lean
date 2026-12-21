import CutOverlaps.SingleGain
import CutOverlaps.PrefixEntropy

/-! First fix the span, then let the shortest row grow. Both entropy
remainders are uniform in the number and positions of all cuts. -/

noncomputable section
open Finset MeasureTheory MobiusOverlaps.Cuts Filter
open scoped Classical
namespace CutOverlaps.Dictionary.Layout
open Transfer Information

variable {A K : Type*} [Fintype K] {s : A → RatioMark K}
    (r : ClockRange s) {N n m : ℕ} {S : Finset ℕ} (a : Layout N n m S)

theorem startRate_pos : 0 < startRate K := by
  have h := Tariff.dim_nn (K := K)
  unfold startRate Window.fixed Tariff.width
  positivity

theorem movementRate_nn : 0 ≤ movementRate K :=
  mul_nonneg (mul_nonneg (by norm_num) Tariff.dim_nn) (by unfold extent; positivity)

theorem dependenceRate_nn (D : ℕ) : 0 ≤ dependenceRate K D :=
  add_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity) log_two_pos.le)

include a in
theorem length_cut (B : ℝ) {η : ℝ} (pos : 0 < η) (h : ⌈B/η⌉₊ ≤ n) :
    m*B ≤ η*N := by
  have b : B ≤ (n:ℝ)*η := (div_le_iff₀ pos).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr h))
  have k : m*n ≤ N := by
    have l := sum_le_sum (s := univ) fun j _ => a.short j
    simpa only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,a.total] using l
  have e : (m:ℝ)*n ≤ N := by exact_mod_cast k
  linarith only [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_left e pos.le]

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Fintype A]
    [Nonempty A] {p : Process A}

def leading (p : Process A) := startRate K*(r.hi+1) + movementRate K*(sourceRate p+1)

omit [Nonempty A] in
theorem leading_pos (p : Process A) : 0 < leading r p := by
  have h : 0 ≤ sourceRate p := le_ciInf fun _ => Cells.entropy_nonneg _ MeasurableSet.univ _ _
  exact add_pos_of_pos_of_nonneg
    (mul_pos startRate_pos (add_pos (r.positive.trans_le r.ordered) zero_lt_one))
    (mul_nonneg movementRate_nn (add_nonneg h zero_le_one))

variable (c : A → Space K) (hp : p.Positive)

theorem uniform_gain (norm : normalized s c) {D : ℕ} (pos : 0 < D)
    {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ {N m : ℕ} {S : Finset ℕ} (a : Layout N n m S),
      n ≤ N → ∀ θ : K → Fin 3,
      a.singleGain s c (a.laws hp) θ D (a.joint hp) (r.horizon N) ≤
        (leading r p+ε)*N := by
  let d := (D:ℝ) + dependenceRate K D + 1
  have hd : 0 < d := add_pos_of_nonneg_of_pos
    (add_nonneg (Nat.cast_nonneg _) (dependenceRate_nn D)) zero_lt_one
  let η := ε/d
  have hη : 0 < η := div_pos ep hd
  filter_upwards [uniform hp hη,Natural.eventual_spread s c p norm hη,
    eventually_ge_atTop ⌈cutPrice K D/η⌉₊,eventually_ge_atTop 1]
    with n hs hf hcut large N m S a big θ
  have h₁ : (r.horizon N:ℝ) ≤ (r.hi+1)*N := by
    have obj : (1:ℝ) ≤ N := by exact_mod_cast large.trans big
    linarith only [r.upper_bound N,obj]
  have time := mul_le_mul_of_nonneg_left h₁ (startRate_pos (K := K)).le
  have movement := mul_le_mul_of_nonneg_left (hs a big).1 (movementRate_nn (K := K))
  have word := mul_le_mul_of_nonneg_left (hf a big) (Nat.cast_nonneg D)
  have corr := mul_le_mul_of_nonneg_left (hs a big).2 (dependenceRate_nn (K := K) D)
  have edge := a.length_cut (cutPrice K D) hη hcut
  have budget : (D+dependenceRate K D+1)*η*N = ε*N := by
    rw [show (D+dependenceRate K D+1)*η = ε from mul_div_cancel₀ _ hd.ne']
  apply (a.single_bound s c θ D (r.horizon N) hp norm pos
    (a.actual_room s c (a.laws hp) r)).trans
  unfold leading
  linarith only [time,movement,word,corr,edge,budget]

end CutOverlaps.Dictionary.Layout
