module

public import PriceLow.Product

/-! A two-coordinate phase of order p^(k+1). Multiplying by p^k
leaves a mixed second difference of order p, whereas the ordinary
degree of the original phase is at most 2+k(p−1). -/

@[expose] public section
noncomputable section
namespace PhasePrices.Low

open PhasePrices.Polar

variable (p : ℕ) [hp : Fact p.Prime] (k : ℕ)

/-- The standard generator of the subgroup of order p^(k+1). -/
def root : UnitAddCircle := ((1 / ((p^(k+1) : ℕ) : ℝ) : ℝ) : UnitAddCircle)

theorem root_order : addOrderOf (root p k) = p^(k+1) :=
  AddCircle.addOrderOf_period_div (p := (1 : ℝ)) (pow_pos hp.out.pos _)

/-- Multiply the two least nonnegative digits and divide by p^(k+1)
in the additive circle. -/
def phase (x : ZMod p × ZMod p) : UnitAddCircle :=
  (digit x.1 * digit x.2) • root p k

theorem phase_torsion : p^(k+1) • phase p k = 0 := by
  funext x
  rw [Pi.smul_apply,phase,smul_comm,← root_order p k,addOrderOf_nsmul_eq_zero,smul_zero]
  rfl

private theorem digit_one : digit (1 : ZMod p) = 1 := by
  rw [digit,ZMod.val_one,Nat.cast_one]

theorem phase_order : addOrderOf (phase p k) = p^(k+1) := by
  apply Nat.dvd_antisymm (addOrderOf_dvd_iff_nsmul_eq_zero.mpr (phase_torsion p k))
  have h := congrFun (addOrderOf_nsmul_eq_zero (phase p k)) (1,1)
  have hv : phase p k (1,1) = root p k := by simp [phase,digit_one]
  rw [Pi.smul_apply,hv,Pi.zero_apply] at h
  rw [← root_order p k]
  exact addOrderOf_dvd_iff_nsmul_eq_zero.mpr h

theorem phase_test : dd 2 (p^k • phase p k) ![(1,0),(0,1)] ≠ 0 := by
  rw [dd,Fin.prod_univ_two,eval_pair]
  have h0 : digit (0 : ZMod p) = 0 := by rw [digit,ZMod.val_zero,Nat.cast_zero]
  simp [phase,digit_one,h0]
  intro he
  have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr he
  rw [root_order] at hd
  exact (Nat.pow_lt_pow_right hp.out.one_lt (Nat.lt_succ_self k)).not_ge
    (Nat.le_of_dvd (pow_pos hp.out.pos _) hd)

private theorem eval_phase (x : Table ℤ (ZMod p × ZMod p)) :
    eval (phase p k) x =
      eval (fun z : ZMod p × ZMod p => digit z.1 * digit z.2) x • root p k := by
  induction x using table_ind with
  | point a => rw [eval_pt,eval_pt,phase]
  | add u v hu hv => rw [map_add,hu,hv,map_add,add_smul]
  | smul c x hx => rw [map_smul,hx,map_smul,smul_assoc]

private theorem rectangle_zero (r s : ℕ) (h : 2+k*(p-1) < r+s)
    (x : Table ℤ (ZMod p)) (hx : x ∈ aug ℤ (ZMod p) ^ r)
    (y : Table ℤ (ZMod p)) (hy : y ∈ aug ℤ (ZMod p) ^ s) :
    eval (phase p k) (box x y) = 0 := by
  obtain ⟨a,ha,hu⟩ := digit_dvd hx
  obtain ⟨b,hb,hv⟩ := digit_dvd hy
  have hsum : k+1 ≤ a+b := by
    by_contra! he
    have ht := Nat.mul_le_mul_right (p-1) (show a+b ≤ k by omega)
    rw [add_mul] at ht
    omega
  rw [eval_phase,box_eval,← addOrderOf_dvd_iff_zsmul_eq_zero,root_order,Nat.cast_pow]
  exact (pow_dvd_pow _ hsum).trans (by rw [pow_add]; exact mul_dvd_mul hu hv)

theorem phase_degree : DegreeLT (2+k*(p-1)+1) (phase p k) := by
  rintro ⟨x,y⟩ v
  rw [← box_pt]
  refine box_ind (r := 0) (s := 0) (fun z => eval (phase p k) z = 0)
    (fun _ _ h₁ h₂ => by rw [map_add,h₁,h₂,add_zero]) _ _ (by simp) (by simp) v ?_
  intro i j hij
  exact rectangle_zero p k i j (by omega)

end PhasePrices.Low
