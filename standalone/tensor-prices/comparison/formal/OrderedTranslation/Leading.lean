module

public import OrderedTranslation.Filtration

@[expose] public section

/-!
# Leading commutators in the lower central series

Only one input of the bracket is allowed to be in the first layer.
This suffices for realizing all monomials by induction.
-/

namespace OrderedPhases.Calculus

open scoped commutatorElement

variable {G : Type*} [Group G] {r : ℕ}

theorem bracket_left (x y z : G) :
    ⁅x*y,z⁆ = x * ⁅y,z⁆ * x⁻¹ * ⁅x,z⁆ := by
  simp only [commutatorElement_def]
  group

theorem bracket_right (x y z : G) :
    ⁅x,y*z⁆ = ⁅x,y⁆ * (y * ⁅x,z⁆ * y⁻¹) := by
  simp only [commutatorElement_def]
  group

theorem bracket_deep (x : G) {y : G} (hy : y ∈ lowerCentralSeries G r) :
    ⁅x,y⁆ ∈ lowerCentralSeries G (r+1) := by
  rw [central_step]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) hy

theorem leading_congr {x x' y y' : G} (hy : y ∈ lowerCentralSeries G r)
    (left : trunc G 1 x' = trunc G 1 x)
    (right : trunc G (r+1) y' = trunc G (r+1) y) :
    trunc G (r+2) ⁅x',y'⁆ = trunc G (r+2) ⁅x,y⁆ := by
  let d := x⁻¹*x'
  let e := y⁻¹*y'
  have hd : d ∈ lowerCentralSeries G 1 := by
    rw [← trunc_one]
    unfold d
    rw [map_mul,map_inv,left,inv_mul_cancel]
  have he : e ∈ lowerCentralSeries G (r+1) := by
    rw [← trunc_one]
    unfold e
    rw [map_mul,map_inv,right,inv_mul_cancel]
  have hd' : trunc G (r+2) ⁅d,y⁆ = 1 := by
    rw [trunc_one]
    exact lowerCentralSeries_antitone (by omega : r+2 ≤ 1+r+1)
      (lcs_bracket 1 r (Subgroup.commutator_mem_commutator hd hy))
  have he' : trunc G (r+2) ⁅x',e⁆ = 1 := (trunc_one _ _).mpr (bracket_deep _ he)
  rw [show y'=y*e by simp [e],bracket_right,map_mul,map_mul,map_mul,he',mul_one,
    map_inv,mul_inv_cancel,mul_one,show x'=x*d by simp [d],bracket_left,
    map_mul,map_mul,map_mul,hd',mul_one,map_inv,mul_inv_cancel,one_mul]

theorem leading_powers (x : G) {y : G} (hy : y ∈ lowerCentralSeries G r) (m n : ℕ) :
    trunc G (r+2) ⁅x^m,y^n⁆ = trunc G (r+2) (⁅x,y⁆ ^ (m*n)) := by
  have hl : trunc G (r+2) ⁅x^m,y⁆ = trunc G (r+2) (⁅x,y⁆ ^ m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ,bracket_left,map_mul,map_mul,map_mul,map_inv,
        (trunc_commute _ (bracket_deep x hy) (x^m)).symm.mul_inv_cancel,ih,
        pow_succ',map_mul]
  rw [pow_mul,map_pow,← hl]
  induction n with
  | zero => rw [pow_zero, pow_zero]; simp; exact (trunc G (r+2)).map_one
  | succ n ih =>
    rw [pow_succ,bracket_right,map_mul,map_mul,map_mul,map_inv,
      (trunc_commute _ (bracket_deep (x^m) hy) (y^n)).symm.mul_inv_cancel,ih,pow_succ]

end OrderedPhases.Calculus
