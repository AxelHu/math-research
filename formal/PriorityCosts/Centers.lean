import PriorityCosts.Tail

/-!
The inverse rows, unconstrained vector and the two projected centers
from Section 2. Ranks are indexed backwards, so position i denotes the
paper's position n-i. In particular the third tail uses B 3 - B 2.
-/
noncomputable section
namespace PriorityCosts
open Finset

def row (k i : ℕ) : ℝ := (-1:ℝ)^(k-1-i) * ((k-1).choose i : ℝ)

def raw (n i : ℕ) : ℝ :=
  ∑ k ∈ range n, (n.choose (k+1) : ℝ) * Real.sqrt (↑k+1) * row (k+1) i

def mass (k : ℕ) (B : ℕ → ℝ) := ∑ i ∈ range k, row k i * B i

def rho (n k : ℕ) := mass k (raw n)

def eight (i : ℕ) := raw 8 i - rho 8 3 / 6 * row 3 i

def m3 := -(252*rho 9 3+21*rho 9 6)/1071
def m6 := -(21*rho 9 3+6*rho 9 6)/1071

def nine (i : ℕ) := raw 9 i + m3 * row 3 i + m6 * row 6 i
def gap := nine 3 - nine 2
def eta := (83*m3-64*m6-gap)/84

theorem mass_add (k : ℕ) (f g : ℕ → ℝ) :
    mass k (fun i => f i + g i) = mass k f + mass k g := by
  simp only [mass, mul_add, sum_add_distrib]

theorem mass_sub (k : ℕ) (f g : ℕ → ℝ) :
    mass k (fun i => f i - g i) = mass k f - mass k g := by
  simp only [mass, mul_sub, sum_sub_distrib]

theorem mass_mul (k : ℕ) (r : ℝ) (f : ℕ → ℝ) :
    mass k (fun i => r * f i) = r * mass k f := by
  simp only [mass, mul_sum]
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

theorem gram33 : mass 3 (row 3) = 6 := by
  norm_num [mass,row,sum_range_succ,Nat.choose]

theorem gram36 : mass 3 (row 6) = -21 := by
  norm_num [mass,row,sum_range_succ,Nat.choose]

theorem gram63 : mass 6 (row 3) = -21 := by
  norm_num [mass,row,sum_range_succ,Nat.choose]

theorem gram66 : mass 6 (row 6) = 252 := by
  norm_num [mass,row,sum_range_succ,Nat.choose]

theorem projected_eight : mass 3 eight = 0 := by
  unfold eight
  rw [mass_sub,mass_mul,gram33,rho]
  ring

theorem projected_nine : mass 3 nine = 0 ∧ mass 6 nine = 0 := by
  unfold nine
  simp only [mass_add,mass_mul,gram33,gram36,gram63,gram66,m3,m6,rho]
  constructor <;> ring

theorem delta_formula : gap = raw 9 3 - raw 9 2 - m3 + 20*m6 := by
  norm_num [gap,nine,row,Nat.choose]
  ring

end PriorityCosts
