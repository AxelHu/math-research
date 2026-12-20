import PriorityCosts.Bounds

/-! The eight-label primal obstruction and its exact projection loss. -/

noncomputable section
namespace PriorityCosts
open Finset

/-- a k is the mass of one particular k-set in an exchangeable model.
If i labels follow the chosen label, the available k-sets number (i choose k-1). -/
def load (n : ℕ) (a : ℕ → ℝ) (i : ℕ) :=
  ∑ j ∈ range n, (i.choose j : ℝ) * a (j+1)

theorem triple_load (n : ℕ) (a : ℕ → ℝ) : mass 3 (load (n+3) a) = a 3 := by
  have h : ∀ i, i ≤ 2 → load (n+3) a i = load 3 a i := by
    intro i hi
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold load at ih ⊢
      rw [show n+1+3 = n+3+1 by omega, sum_range_succ, ih,
          Nat.choose_eq_zero_of_lt (show i < n+3 by omega)]
      simp
  have eq : mass 3 (load (n+3) a) = mass 3 (load 3 a) := by
    apply sum_congr rfl
    intro i hi
    rw [h i (Nat.le_of_lt_succ (mem_range.mp hi))]
  rw [eq]
  norm_num [mass,load,row,sum_range_succ,Nat.choose]
  ring

theorem no_eight_load (a : ℕ → ℝ) (ha : 0 ≤ a 3) :
    ¬ ∀ i < 8, load 8 a i = raw 8 i := by
  intro h
  have eq : mass 3 (load 8 a) = mass 3 (raw 8) := by
    apply sum_congr rfl
    intro i hi
    rw [h i ((mem_range.mp hi).trans (by decide))]
  rw [triple_load 5 a] at eq
  exact (not_lt_of_ge ha) (eq.trans_lt negative_mass)

def distance (f g : ℕ → ℝ) := ∑ i ∈ range 8, (f i - g i)^2

theorem correction (L : ℕ → ℝ) :
    distance L (raw 8) =
      distance L eight + (rho 8 3)^2/6 - rho 8 3/3 * mass 3 L := by
  norm_num [distance,eight,mass,sum_range_succ,row,Nat.choose]
  have h : rho 8 3 = raw 8 0 - 2 * raw 8 1 + raw 8 2 := by
    unfold rho
    norm_num [mass,row,sum_range_succ,Nat.choose]
    ring
  linarith only [congrArg (fun x : ℝ => rho 8 3 * x) h]

theorem projection_lower (L : ℕ → ℝ) (h : 0 ≤ mass 3 L) :
    distance L eight + (rho 8 3)^2/6 ≤ distance L (raw 8) := by
  have hn := mul_nonpos_of_nonpos_of_nonneg (show rho 8 3 / 3 ≤ 0 by
    linarith only [eight_bounds.2]) h
  linarith only [correction L,hn]

theorem projected_distance :
    distance eight (raw 8) / 8 = (rho 8 3)^2/48 := by
  rw [correction,projected_eight]
  have h : distance eight eight = 0 := by simp [distance]
  rw [h]
  ring

end PriorityCosts
