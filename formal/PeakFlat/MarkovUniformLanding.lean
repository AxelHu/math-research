import PeakFlat.PositiveMarkovPowers

/-! A positive stochastic power gives a single lower landing bound
for all later times and every pair of states. -/
noncomputable section
namespace PeakFlat.MarkovUniformLanding
open Finset PeakFlat.PositiveMarkovPowers
variable {S : Type*} [Fintype S]

theorem power_add_mul (P : S→S→ℝ) (n m : ℕ) (i j : S) :
    power P (n+m) i j=∑ k,power P n i k*power P m k j := by
  induction n generalizing i with
  | zero =>
      classical
      simp only [zero_add,power,ite_mul,one_mul,zero_mul]
      simp
  | succ n ih =>
      rw [Nat.succ_add,power]
      simp only [ih, power, mul_sum, sum_mul]
      rw [sum_comm]
      simp only [mul_assoc]

theorem uniform_landing_of_positive_power [Nonempty S]
    (P : S→S→ℝ) (hP : ∀ i j,0≤P i j) (hRows : ∀ i,∑ j,P i j=1)
    (D : ℕ) (hD : ∀ i j,0<power P D i j) :
    ∃ δ : ℝ,0<δ ∧ ∀ n≥D,∀ i j,δ≤power P n i j := by
  classical
  obtain ⟨a,_,ha⟩ := exists_min_image (univ : Finset (S×S))
    (fun k=>power P D k.1 k.2) univ_nonempty
  refine ⟨power P D a.1 a.2,hD _ _,?_⟩
  intro n hn i j
  have e : n-D+D=n := Nat.sub_add_cancel hn
  have H (k : S) := ha (k,j) (mem_univ _)
  rw [←e,power_add_mul]
  have J := sum_le_sum (s:=univ) (fun k _=>mul_le_mul_of_nonneg_left (H k)
    (power_nonnegative P hP (n-D) i k))
  simpa only [←sum_mul,power_rows P hRows,one_mul] using J

#print axioms uniform_landing_of_positive_power
end PeakFlat.MarkovUniformLanding
