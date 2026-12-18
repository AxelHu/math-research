import PeakFlat.EntropyBarrier

/-! Finite positive tests for the paper's consecutive renewal blocks.
The factors are linear in the real parts of the phases, so their
transfer to the actual Fourier measure uses signed frequencies only. -/
noncomputable section
namespace PeakFlat.PositiveBlockTests
open Finset
variable {S E : Type*} [Fintype E]

def testExpectation (P : ℕ→S→E→ℝ) (next : ℕ→S→E→S) (f : ℕ→S→E→ℝ) :
    ℕ → ℕ → S → ℝ
  | _,0,_ => 1
  | t,n+1,s => ∑ e,P t s e*f t s e*testExpectation P next f (t+1) n (next t s e)

theorem testExpectation_bounds (P : ℕ→S→E→ℝ) (next : ℕ→S→E→S) (f : ℕ→S→E→ℝ)
    (hP : ∀ t s e,0≤P t s e) (hf : ∀ t s e,0≤f t s e) {a b : ℝ}
    (hA : ∀ t s,a≤∑ e,P t s e*f t s e) (hB : ∀ t s,∑ e,P t s e*f t s e≤b)
    (ha : 0≤a) (hb : 0≤b) (n t : ℕ) (s : S) :
    a^n≤testExpectation P next f t n s ∧ testExpectation P next f t n s≤b^n := by
  induction n generalizing t s with
  | zero => simp only [testExpectation,pow_zero,le_refl,and_self]
  | succ n ih =>
    simp only [testExpectation]
    constructor
    · calc
        _ = a*a^n := pow_succ' _ _
        _ ≤ (∑ e,P t s e*f t s e)*a^n := mul_le_mul_of_nonneg_right (hA t s) (pow_nonneg ha n)
        _ ≤ _ := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum (fun e _=>mul_le_mul_of_nonneg_left
            (ih (t+1) (next t s e)).1 (mul_nonneg (hP _ _ _) (hf _ _ _)))
    · calc
        _ ≤ (∑ e,P t s e*f t s e)*b^n := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum (fun e _=>mul_le_mul_of_nonneg_left
            (ih (t+1) (next t s e)).2 (mul_nonneg (hP _ _ _) (hf _ _ _)))
        _ ≤ b*b^n := mul_le_mul_of_nonneg_right (hB t s) (pow_nonneg hb n)
        _ = _ := (pow_succ' _ _).symm

theorem testExpectation_mean_bounds (P : ℕ→S→E→ℝ) (next : ℕ→S→E→S) (y : ℕ→S→E→ℝ)
    (hP : ∀ t s e,0≤P t s e) (hMass : ∀ t s, ∑ e,P t s e=1) (hy : ∀ t s e,|y t s e|≤1)
    {b : ℝ} (hb : 0≤b) (hb₁ : b≤1) (hMean : ∀ t s,b≤∑ e,P t s e*y t s e)
    {α : ℝ} (hα : 0≤α) (hα₁ : α≤1) (n t : ℕ) (s : S) :
    (1+α*b)^n≤testExpectation P next (fun j u e=>1+α*y j u e) t n s ∧
    testExpectation P next (fun j u e=>1-α*y j u e) t n s≤(1-α*b)^n := by
  have h0 (t : ℕ) (s : S) (e : E) : -α≤α*y t s e ∧ α*y t s e≤α := by
    constructor
    · simpa only [mul_neg,mul_one] using mul_le_mul_of_nonneg_left (abs_le.mp (hy t s e)).1 hα
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_le.mp (hy t s e)).2 hα
  have hPlus (t : ℕ) (s : S) :
      (∑ e,P t s e*(1+α*y t s e))=1+α*(∑ e,P t s e*y t s e) := by
    simp_rw [mul_add,mul_one,show ∀ e,P t s e*(α*y t s e)=α*(P t s e*y t s e) from fun e=>by ring]
    rw [Finset.sum_add_distrib,hMass,Finset.mul_sum]
  have hMinus (t : ℕ) (s : S) :
      (∑ e,P t s e*(1-α*y t s e))=1-α*(∑ e,P t s e*y t s e) := by
    simp_rw [mul_sub,mul_one,show ∀ e,P t s e*(α*y t s e)=α*(P t s e*y t s e) from fun e=>by ring]
    rw [Finset.sum_sub_distrib,hMass,Finset.mul_sum]
  have hAB : α*b≤α := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hb₁ hα
  have H₁ := testExpectation_bounds P next (fun j u e=>1+α*y j u e) hP
    (fun j u e=>by linarith only [(h0 j u e).1,hα₁]) (a:=1+α*b) (b:=1+α)
    (fun j u=>by rw [hPlus]; exact add_le_add_right (mul_le_mul_of_nonneg_left (hMean j u) hα) 1)
    (fun j u=>by
      have H := Finset.sum_le_sum (s:=(Finset.univ : Finset E))
        (fun e _=>mul_le_mul_of_nonneg_left (show 1+α*y j u e≤1+α from by linarith only [(h0 j u e).2]) (hP j u e))
      rwa [←Finset.sum_mul,hMass,one_mul] at H)
    (by positivity) (by positivity) n t s
  have H₂ := testExpectation_bounds P next (fun j u e=>1-α*y j u e) hP
    (fun j u e=>by linarith only [(h0 j u e).2,hα₁]) (a:=0) (b:=1-α*b)
    (fun j u=>Finset.sum_nonneg (fun e _=>mul_nonneg (hP j u e) (by linarith only [(h0 j u e).2,hα₁])))
    (fun j u=>by rw [hMinus]; exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hMean j u) hα) 1)
    le_rfl (by linarith only [hAB,hα₁]) n t s
  exact ⟨H₁.1,H₂.2⟩

omit [Fintype E] in
theorem log_linear_product_lower {n : ℕ} (y : Fin n→ℝ) (hy : ∀ j,|y j|≤1)
    {α : ℝ} (hα : |α|≤1/2) :
    α*(∑ j : Fin n,y j)-(n:ℝ)*α^2≤Real.log (∏ j : Fin n,(1+α*y j)) := by
  have hMul (j : Fin n) : |α*y j|≤|α| := by
    rw [abs_mul]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (hy j) (abs_nonneg α)
  have hF (j : Fin n) : 0<1+α*y j := by
    have H := (abs_le.mp ((hMul j).trans hα)).1
    linarith only [H]
  rw [Real.log_prod (fun j _=>(hF j).ne')]
  have H : (∑ j : Fin n,(α*y j-α^2))≤∑ j : Fin n,Real.log (1+α*y j) := by
    apply Finset.sum_le_sum
    intro j _
    have hSq : (α*y j)^2≤α^2 := by
      rw [←sq_abs (α*y j),←sq_abs α]
      exact (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).mpr (hMul j)
    exact (sub_le_sub_left hSq _).trans (PeakFlat.EntropyBarrier.log_one_add_lower ((hMul j).trans hα))
  simpa only [Finset.sum_sub_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul] using H

#print axioms testExpectation_mean_bounds
#print axioms log_linear_product_lower
end PeakFlat.PositiveBlockTests
