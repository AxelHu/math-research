import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Finite conditioning on the actual terminal projected cell. The
harmonic weights are future hit probabilities, not a restriction
chosen from the future during the one-step count. -/
noncomputable section
namespace ConditionalPowers.FinalCellConditioning
open Finset
variable {I : Type*} [Fintype I]

def conditionedMass (p h : ℕ→I→ℝ) (P : ℝ) (n : ℕ) (i : I) : ℝ :=
  p n i*h n i/P

def conditionedTransition (K : ℕ→I→I→ℝ) (h : ℕ→I→ℝ) (n : ℕ) (i j : I) : ℝ :=
  if h n i=0 then K n i j else K n i j*h (n+1) j/h n i

omit [Fintype I] in
lemma conditioned_mass_nonneg (p h : ℕ→I→ℝ) {P : ℝ} (hP : 0<P)
    (hp : ∀ n i,0≤p n i) (hh : ∀ n i,0≤h n i) (n : ℕ) (i : I) :
    0≤conditionedMass p h P n i := div_nonneg (mul_nonneg (hp n i) (hh n i)) hP.le

lemma transition_probability (K : ℕ→I→I→ℝ) (h : ℕ→I→ℝ)
    (hK : ∀ n i j,0≤K n i j) (hK1 : ∀ n i,∑ j,K n i j=1)
    (hh : ∀ n i,0≤h n i) (hH : ∀ n i,h n i=∑ j,K n i j*h (n+1) j)
    (n : ℕ) (i : I) :
    (∀ j,0≤conditionedTransition K h n i j) ∧
      ∑ j,conditionedTransition K h n i j=1 := by
  by_cases hi : h n i=0
  · simpa only [conditionedTransition,hi,if_true] using And.intro (hK n i) (hK1 n i)
  · simp only [conditionedTransition,hi,if_false]
    refine ⟨fun j=>div_nonneg (mul_nonneg (hK n i j) (hh (n+1) j)) (hh n i),?_⟩
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul,← hH,mul_inv_cancel₀ hi]

lemma harmonic_mass_conserved (p h : ℕ→I→ℝ) (K : ℕ→I→I→ℝ)
    (hp : ∀ n j,p (n+1) j=∑ i,p n i*K n i j)
    (hH : ∀ n i,h n i=∑ j,K n i j*h (n+1) j) (n : ℕ) :
    (∑ i,p n i*h n i)=∑ i,p 0 i*h 0 i := by
  induction n with
  | zero => rfl
  | succ k ih =>
    calc
      _ = ∑ j,∑ i,p k i*(K k i j*h (k+1) j) := by
        simp only [hp,Finset.sum_mul,mul_assoc]
      _ = ∑ i,p k i*h k i := by rw [Finset.sum_comm]; simp only [← Finset.mul_sum,← hH]
      _ = _ := ih

theorem conditional_recurrence (p h : ℕ→I→ℝ) (K : ℕ→I→I→ℝ)
    (hp : ∀ n j,p (n+1) j=∑ i,p n i*K n i j)
    (hK : ∀ n i j,0≤K n i j) (hh : ∀ n i,0≤h n i)
    (hH : ∀ n i,h n i=∑ j,K n i j*h (n+1) j)
    {P : ℝ} (hP : 0<P) (n : ℕ) (j : I) :
    conditionedMass p h P (n+1) j=
      ∑ i,conditionedMass p h P n i*conditionedTransition K h n i j := by
  unfold conditionedMass
  rw [hp,Finset.sum_mul,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : h n i=0
  · have H : K n i j*h (n+1) j=0 := by
      have h := Finset.single_le_sum (s:=univ) (f:=fun j=>K n i j*h (n+1) j)
        (fun j _=>mul_nonneg (hK n i j) (hh (n+1) j)) (mem_univ j)
      rw [← hH,hi] at h
      exact le_antisymm h (mul_nonneg (hK n i j) (hh (n+1) j))
    rw [show p n i*K n i j*h (n+1) j = p n i*(K n i j*h (n+1) j) by ring,H]
    simp [hi]
  · simp only [conditionedTransition,hi,if_false]
    field_simp [hi,hP.ne']

theorem conditioned_mass_normalized (p h : ℕ→I→ℝ) (K : ℕ→I→I→ℝ)
    (hp : ∀ n j,p (n+1) j=∑ i,p n i*K n i j)
    (hH : ∀ n i,h n i=∑ j,K n i j*h (n+1) j)
    (hP : 0<∑ i,p 0 i*h 0 i) (n : ℕ) :
    ∑ i,conditionedMass p h (∑ j,p 0 j*h 0 j) n i=1 := by
  simp only [conditionedMass,div_eq_mul_inv,← Finset.sum_mul,
    harmonic_mass_conserved p h K hp hH n,mul_inv_cancel₀ hP.ne']

omit [Fintype I] in
theorem terminal_cell_mass [DecidableEq I] (p h : ℕ→I→ℝ) (cell : Finset I) (n : ℕ)
    (hTerminal : ∀ i,h n i=(if i∈cell then 1 else 0))
    {P : ℝ} (E : Finset I) :
    (∑ i∈E,conditionedMass p h P n i) = (∑ i∈E∩cell,p n i)/P := by
  classical
  simp only [conditionedMass,hTerminal,div_eq_mul_inv,← Finset.sum_mul]
  congr 1
  rw [← Finset.filter_mem_eq_inter,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i∈cell <;> simp [hi]

end ConditionalPowers.FinalCellConditioning
