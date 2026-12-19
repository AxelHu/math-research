import PeakFlat.PrimitiveMarkovBlocks
import Mathlib.Data.Finset.Lattice.Fold

/-! Positive walks and actual stochastic powers. Consecutive positive
return lengths at one accessible state imply a common positive power.
The two specific return paths must still be constructed for each model. -/
noncomputable section
namespace PeakFlat.PositiveMarkovPowers
open Finset PeakFlat.MarkovMinorization PeakFlat.PrimitiveMarkovBlocks
variable {S : Type*} [Fintype S]

inductive Walk (P : S→S→ℝ) : ℕ→S→S→Prop
  | zero (i : S) : Walk P 0 i i
  | cons {n : ℕ} {i j k : S} : 0<P i j → Walk P n j k → Walk P (n+1) i k

omit [Fintype S] in
theorem Walk.append {P : S→S→ℝ} {m n : ℕ} {i j k : S}
    (h : Walk P m i j) (g : Walk P n j k) : Walk P (m+n) i k := by
  induction h with
  | zero => simpa only [zero_add] using g
  | @cons m i j k he _ ih =>
      rw [Nat.add_right_comm m 1 n]
      exact Walk.cons he (ih g)

omit [Fintype S] in
theorem Walk.repeat {P : S→S→ℝ} {m : ℕ} {i : S} (h : Walk P m i i) (r : ℕ) :
    Walk P (r*m) i i := by
  induction r with
  | zero => rw [zero_mul]; exact Walk.zero i
  | succ r ih => rw [Nat.succ_mul]; exact ih.append h

def power (P : S→S→ℝ) : ℕ→S→S→ℝ
  | 0 => fun i j => by classical exact if i=j then 1 else 0
  | n+1 => fun i j => ∑ k,P i k*power P n k j

theorem power_nonnegative (P : S→S→ℝ) (hP : ∀ i j,0≤P i j) :
    ∀ n i j,0≤power P n i j := by
  intro n
  induction n with
  | zero =>
      intro i j
      classical
      simp only [power]
      split <;> norm_num
  | succ n ih =>
      intro i j
      exact sum_nonneg (fun k _ => mul_nonneg (hP i k) (ih k j))

theorem Walk.power_positive {P : S→S→ℝ} (hP : ∀ i j,0≤P i j)
    {n : ℕ} {i j : S} (h : Walk P n i j) : 0<power P n i j := by
  induction h with
  | zero => simp [power]
  | @cons n i k j h₁ h₂ ih =>
      suffices 0 < ∑ l,P i l*power P n l j by exact this
      exact (mul_pos h₁ ih).trans_le (single_le_sum
        (fun l _=>mul_nonneg (hP i l) (power_nonnegative P hP n l j)) (mem_univ k))

theorem power_rows (P : S→S→ℝ) (hP : ∀ i,∑ j,P i j=1) :
    ∀ n i, ∑ j,power P n i j=1 := by
  intro n
  induction n with
  | zero =>
      intro i
      classical
      simp [power]
  | succ n ih =>
      intro i
      simp only [power]
      rw [sum_comm]
      simpa only [←mul_sum,ih,mul_one] using hP i

theorem power_step_eq_iterate (P : S→S→ℝ) (n : ℕ) (v : S→ℂ) :
    step (power P n) v=iterate P n v := by
  induction n with
  | zero =>
      classical
      ext i
      simp [step,weighted,power,iterate,apply_ite Complex.ofReal,ite_mul]
  | succ n ih =>
      ext i
      simp only [iterate,Function.comp_apply,←ih,step,weighted,power]
      push_cast
      simp only [sum_mul]
      rw [sum_comm]
      simp only [mul_sum,mul_assoc]

theorem power_stationary (P : S→S→ℝ) (π : S→ℝ) (hπ : ∀ j,∑ i,π i*P i j=π j) :
    ∀ n j,∑ i,π i*power P n i j=π j := by
  intro n
  induction n with
  | zero =>
      intro j
      classical
      simp [power,mul_ite]
  | succ n ih =>
      intro j
      simp only [power,mul_sum,←mul_assoc]
      rw [sum_comm]
      simpa only [←sum_mul,hπ] using ih j

omit [Fintype S] in
theorem consecutive_returns_fill {P : S→S→ℝ} {a : S} {L : ℕ} (hL : 0<L)
    (w₀ : Walk P L a a) (w₁ : Walk P (L+1) a a) (n : ℕ) (hn : L*L≤n) :
    Walk P n a a := by
  let q := n/L
  let r := n%L
  have hq : L≤q := (Nat.le_div_iff_mul_le hL).mpr hn
  have hr : r≤q := (Nat.mod_lt _ hL).le.trans hq
  have he : (q-r)*L+r*(L+1)=n := by
    calc
      _ = (q-r+r)*L+r := by ring
      _ = q*L+r := by rw [Nat.sub_add_cancel hr]
      _ = n := by dsimp [q,r]; rw [Nat.mul_comm,Nat.add_comm]; exact Nat.mod_add_div _ _
  exact he ▸ (w₀.repeat (q-r)).append (w₁.repeat r)

theorem accessible_consecutive_returns_positive_power (P : S→S→ℝ) (hP : ∀ i j,0≤P i j)
    (a : S) (u v : S→ℕ) (hU : ∀ i,Walk P (u i) i a) (hV : ∀ j,Walk P (v j) a j)
    (L : ℕ) (hL : 0<L) (w₀ : Walk P L a a) (w₁ : Walk P (L+1) a a) :
    ∃ D : ℕ,0<D ∧ ∀ n≥D,∀ i j,0<power P n i j := by
  let U := univ.sup u
  let V := univ.sup v
  refine ⟨U+V+L*L,by positivity,?_⟩
  intro n hn i j
  have hUi : u i≤U := le_sup (mem_univ i)
  have hVj : v j≤V := le_sup (mem_univ j)
  have hm : L*L≤n-(u i+v j) := by omega
  have Hw := ((hU i).append
    (consecutive_returns_fill hL w₀ w₁ _ hm)).append (hV j)
  have hEq : u i+(n-(u i+v j))+v j=n := by omega
  rw [hEq] at Hw
  exact Hw.power_positive hP

#print axioms accessible_consecutive_returns_positive_power
#print axioms power_step_eq_iterate
#print axioms power_stationary
end PeakFlat.PositiveMarkovPowers
