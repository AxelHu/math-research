import MultiplicativeConvolutions.CalendarListInformation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Interval

/-! Uniform finite lists of actual grid labels after perturbations and
restriction to a final output ball, in the rescaled units of one
renewal block. -/
noncomputable section
namespace MultiplicativeConvolutions.CalendarGridList
open Set Finset
open scoped Classical

variable {I : Type*} [Fintype I]

def gridIndex (q : ℝ) (x : I→ℝ) (i : I) : ℤ := ⌊q*x i⌋

def candidates (M : ℕ) (a : I→ℤ) : Finset (I→ℤ) :=
  Fintype.piFinset (fun i=>Icc (a i-(M:ℤ)) (a i+(M:ℤ)))

theorem candidates_card (M : ℕ) (a : I→ℤ) :
    (candidates M a).card=(2*M+1)^(Fintype.card I) := by
  rw [candidates,Fintype.card_piFinset]
  have H (i : I) : (Finset.Icc (a i-(M:ℤ)) (a i+(M:ℤ))).card=2*M+1 := by
    rw [Int.card_Icc]
    omega
  simp only [H,prod_const,card_univ]

theorem gridIndex_mem_candidates (q : ℝ) (x y : I→ℝ) (M : ℕ)
    (h : ∀ i,|q*x i-q*y i|≤(M:ℝ)) :
    gridIndex q x∈candidates (M+1) (gridIndex q y) := by
  apply Fintype.mem_piFinset.mpr
  intro i
  have a := Int.floor_le (q*x i)
  have b := Int.lt_floor_add_one (q*x i)
  have c := Int.floor_le (q*y i)
  have d := Int.lt_floor_add_one (q*y i)
  obtain ⟨h₁,h₂⟩ := abs_le.mp (h i)
  have hl : (⌊q*y i⌋:ℝ)-((M:ℝ)+1)≤⌊q*x i⌋ := by linarith
  have hu : (⌊q*x i⌋:ℝ)≤(⌊q*y i⌋:ℝ)+((M:ℝ)+1) := by linarith
  exact Finset.mem_Icc.mpr ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩

theorem gridIndex_from_affine_hit {q t : ℝ} (hq : 0<q) (ht : 0≤t) (hqt : q*t≤1)
    (x z y : I→ℝ) {ε : ℝ} (hRadi : q*ε≤1) (M : ℕ)
    (hz : ∀ i,|z i|≤M) (hHit : ∀ i,|x i+t*z i-y i|≤ε) :
    gridIndex q x∈candidates (M+2) (gridIndex q y) := by
  have H (i : I) : |q*x i-q*y i|≤((M+1:ℕ):ℝ) := by
    have h1 : |x i-y i|≤ε+t*M := by
      calc
        _ = |(x i+t*z i-y i)+(-(t*z i))| := by congr 1; ring
        _ ≤ |x i+t*z i-y i|+|-(t*z i)| := abs_add_le _ _
        _ ≤ ε+t*M := by
          rw [abs_neg,abs_mul,abs_of_nonneg ht]
          exact add_le_add (hHit i) (mul_le_mul_of_nonneg_left (hz i) ht)
    rw [←mul_sub,abs_mul,abs_of_pos hq]
    refine (mul_le_mul_of_nonneg_left h1 hq.le).trans ?_
    push_cast
    nlinarith only [hRadi,mul_le_mul_of_nonneg_right hqt (Nat.cast_nonneg (α:=ℝ) M)]
  exact gridIndex_mem_candidates q x y (M+1) H

end MultiplicativeConvolutions.CalendarGridList
